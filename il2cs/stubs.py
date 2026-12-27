"""Older Unity versions list struct methods by stubs that skip the header of a boxed struct. The methods themselves have no entry
anywhere: they are found by the order the linker leaves them in (by name) and by comparing their code with the copy inside the stub."""
import bisect, re, struct
from collections import Counter

IMM8 = set(b'\x6A\x6B\x80\x82\x83\xA8\xB0\xB1\xB2\xB3\xB4\xB5\xB6\xB7\xC0\xC1\xC6\xCD\xEB') | set(range(0x70, 0x80)) | {x for x in range(0x40) if x & 7 == 4}
IMM32 = {0x68, 0x69, 0x81, 0xA9, 0xC7, 0xE8, 0xE9} | {x for x in range(0x40) if x & 7 == 5}
PLAIN = set(range(0x50, 0x60)) | set(range(0x90, 0xA0)) | {0xA4, 0xA5, 0xA6, 0xA7, 0xAA, 0xAB, 0xAC, 0xAD, 0xAE, 0xAF, 0xC3, 0xCC, 0xC9, 0xF4} | set(range(0xB0, 0xC0)) | IMM8 & {0x6A, 0xA8, 0xCD, 0xEB} | {0x68, 0xA9, 0xE8, 0xE9}


def instructions(code, address):
    """(opcode, operand kind, displacement, immediate, target) of each instruction; stops where the bytes make no sense."""
    i, out = 0, []
    while i < len(code):
        start, small, prefix, rex = i, False, 0, 0
        while i < len(code) and code[i] in (0x66, 0xF2, 0xF3, 0xF0, 0x65, 0x2E, 0x3E):
            if code[i] == 0x66: small = True
            if code[i] in (0x66, 0xF2, 0xF3): prefix = code[i]
            i += 1
        if i < len(code) and code[i] & 0xF0 == 0x40: rex = code[i]; i += 1
        if i >= len(code): break
        op = code[i]; i += 1
        table, has, imm = 0, None, 0
        if op == 0x0F:
            if i >= len(code): break
            table, op = 0x0F, code[i]; i += 1
            if op in (0x38, 0x3A): table, op = op, code[i] if i < len(code) else 0; i += 1
            has = not (table == 0x0F and (op in (0x05, 0x0B, 0x31, 0xA2, 0x77) or 0x80 <= op < 0x90 or 0xC8 <= op < 0xD0))
            if table == 0x3A or table == 0x0F and op in (0x70, 0x71, 0x72, 0x73, 0xA4, 0xAC, 0xBA, 0xC2, 0xC4, 0xC5, 0xC6): imm = 1
            elif table == 0x0F and 0x80 <= op < 0x90: imm = 4
        else:
            has = op not in PLAIN and not 0x70 <= op < 0x80 and not (op < 0x40 and op & 7 in (4, 5))
            if op in IMM8: imm = 1
            elif op in IMM32: imm = 2 if small and op not in (0xE8, 0xE9) else 4
            elif 0xB8 <= op < 0xC0: imm = 8 if rex & 8 else 4
            elif op in (0xC2,): has, imm = False, 2
        kind, disp, extra, rip = 'none', None, None, False
        if has:
            if i >= len(code): break
            modrm = code[i]; i += 1
            mod, rm = modrm >> 6, modrm & 7
            extra = modrm >> 3 & 7 if not table and op in (0x80, 0x81, 0x83, 0xC0, 0xC1, 0xD0, 0xD1, 0xD2, 0xD3, 0xF6, 0xF7, 0xFE, 0xFF) else None
            if op in (0xF6, 0xF7) and not table and extra < 2: imm = 1 if op == 0xF6 else 2 if small else 4
            if mod == 3: kind = 'reg'
            else:
                kind, base = 'mem', rm | (rex & 1) << 3
                if rm == 4:
                    if i >= len(code): break
                    sib = code[i]; i += 1
                    base = sib & 7 | (rex & 1) << 3
                    if base & 7 == 5 and mod == 0: disp, base = struct.unpack_from('<i', code.ljust(i + 4, b'\0'), i)[0], None; i += 4
                elif rm == 5 and mod == 0: rip, disp = True, struct.unpack_from('<i', code.ljust(i + 4, b'\0'), i)[0]; i += 4
                if mod == 1: disp = struct.unpack_from('<b', code.ljust(i + 1, b'\0'), i)[0]; i += 1
                elif mod == 2: disp = struct.unpack_from('<i', code.ljust(i + 4, b'\0'), i)[0]; i += 4
                elif disp is None: disp = 0
                if base == 4: kind = 'stack'
        value = int.from_bytes(code[i:i + imm], 'little', signed=True) if imm else None
        i += imm
        if i > len(code): break
        target = None
        if rip: target, kind, disp = address + i + disp, 'data', None
        if op in (0xE8, 0xE9) and not table: target, value = address + i + value, None
        elif not table and (0x70 <= op < 0x80 or op == 0xEB) or table == 0x0F and 0x80 <= op < 0x90: value = None
        out.append(((prefix, table, op, extra), kind, disp, value, target, start))
    return out


def leaf_size(code):
    """Size of a function without an unwind record: up to the first return or jump that nothing before it jumps over."""
    far = 0
    rows = instructions(code, 0)
    for k, (op, kind, _, value, target, start) in enumerate(rows):
        end = rows[k + 1][5] if k + 1 < len(rows) else len(code)
        if not op[1] and (0x70 <= op[2] < 0x80 or op[2] == 0xEB): far = max(far, end + struct.unpack_from('<b', code, end - 1)[0])
        elif op[1] == 0x0F and 0x80 <= op[2] < 0x90: far = max(far, end + struct.unpack_from('<i', code, end - 4)[0])
        elif not op[1] and op[2] == 0xE9 and 0 < target <= len(code): far = max(far, target if target < end + 0x80 else 0)
        if not op[1] and (op[2] in (0xC3, 0xC2, 0xE9, 0xEB, 0xCC) or op[2] == 0xFF and op[3] in (4, 5)) and end > far: return end
    return len(code)


class Stubs:
    def __init__(self, native):
        self.p, self.m, self.native = native.p, native.m, native
        self.where = next(((native.p.bin.base + va, native.p.bin.base + va + size) for name, va, size, *_ in native.p.bin.sections if name == 'il2cpp'), (0, 0))

    def on_struct(self, index):
        x = self.m.methods[index]
        return bool(self.m.types[x.declaring].bits & 1) and not x.flags & 0x10

    def symbol(self, index):
        x = self.m.methods[index]
        clean = lambda s: re.sub(r'[^A-Za-z0-9]', '_', s)
        return clean(self.p.simple_name(x.declaring).split('<')[0].split('`')[0]) + '_' + clean(self.m.string(x.name)) + '_m'

    def code(self, address):
        b = self.p.bin
        size = b.functions.get(address - b.base) or min(self.native.extent(address), 0x400)
        o = b.at(address)
        rows = instructions(b.data[o:o + size], address)
        while rows and rows[-1][0][2] in (0xCC, 0x90) and rows[-1][1] == 'none': rows.pop()
        return [r for r in rows if not (r[0][2] == 0x90 and r[1] == 'none')]

    def profile(self, address, stub):
        """What the code does, comparable between a stub and its method."""
        rows, out = self.code(address), Counter()
        moved = stub and not any(r[0] == (0, 0, 0x83, 0) and r[1] == 'reg' and r[3] == 0x10 for r in rows)
        leaves = {r[4] for r in rows if r[0][2] in (0xE8, 0xE9)}
        for op, kind, disp, value, target, _ in rows:
            if op == (0, 0, 0x83, 0) and kind == 'reg' and value == 0x10 and stub: continue
            if op[2] in (0x55, 0x56, 0x57, 0x53, 0x5D, 0x5E, 0x5F, 0x5B, 0x54, 0x5C, 0x50, 0x51) and op[1] == 0: continue
            if kind == 'stack': out['stack', op[1:3]] += 0.25; continue
            if op[1] == 0 and op[2] in (0x8B, 0x89) and kind == 'reg': out['move'] += 0.25; continue
            if target is not None and (op[2] in (0xE8, 0xE9) and not op[1]): out['call', self.native.follow(target)[-1]] += 3; continue
            if target is not None:
                q = self.p.bin.at(target)
                name = self.names.get(target)
                out['data', name or (self.p.bin.data[q:q + 4] if q and not name and not self.writable(target) else None)] += 3 if name else 1
                continue
            if kind == 'mem' and moved and disp >= 0x10: disp -= 0x10
            out[op, kind, disp if kind == 'mem' else None, value if value is not None and op[2] != 0x83 else None] += 1
            out[op, kind] += 0.5
        return out

    def writable(self, address):
        b = self.p.bin
        return any(flags & 0x80000000 and b.base + va <= address < b.base + va + size for _, va, size, _, _, flags in b.sections)

    def like(self, a, b):
        both, either = sum((a & b).values()), sum((a | b).values())
        return both / either if either else 1.0

    def forward(self, address):
        """The one call of a stub that does nothing but move arguments and results around: (target, instructions)."""
        rows, calls, ready = self.code(address), [], False
        for op, kind, disp, value, target, _ in rows:
            if op == (0, 0, 0xE8, None): calls.append(target)
            elif op == (0, 0, 0x83, 0) and value == 0x10 and kind == 'reg': ready = True
            elif op[1] == 0x0F and op[2] in (0x10, 0x11, 0x28, 0x29, 0x6F, 0x7F, 0xB6, 0xB7, 0x57) or not op[1] and (op[2] in (0x8B, 0x89, 0x8A, 0x88, 0x8D, 0x33, 0xC3) or 0x50 <= op[2] < 0x60):
                if target is not None: return None
            elif not (op[2] in (0x83, 0x81) and not op[1] and op[3] in (0, 5)): return None
        return (calls[0], len(rows)) if len(calls) == 1 and ready else None

    def fixed(self, functions):
        """(address, symbol, assembly) of what is certain, in the order of the program."""
        return sorted((a, self.symbol(items[0][0]), self.p.type_image[self.m.methods[items[0][0]].declaring]) for a, items in functions.items()
                      if self.where[0] <= a < self.where[1] and len({x[0] for x in items}) == 1)

    def resolve(self, functions):
        """Changes {address: [(method, class arguments, own arguments)]} to the methods themselves. Returns the stubs that have to do."""
        b, p = self.p.bin, self.p
        self.names = {a: (k, i) for a, k, i in p.usages()}
        stubs, bodies = {}, {}
        for a, items in list(functions.items()):
            if not any(self.on_struct(x[0]) for x in items): continue
            o = b.at(a)
            if o is None: continue
            skip = 2 if b.data[o:o + 2] == b'\x66\x90' else 0
            if b.data[o + skip:o + skip + 5] == b'\x48\x83\xC1\x10\xE9':
                bodies[a] = a + skip + 9 + struct.unpack_from('<i', b.data, o + skip + 5)[0]
            elif not self.where[0] <= a < self.where[1]: stubs[a] = items
        self.moved = bodies
        for a, t in bodies.items():
            items = functions.pop(a)
            functions[t] = functions.get(t, []) + [x for x in items if x not in functions.get(t, ())]
        # what is certain gives the order; between two neighbours only few methods can follow
        fixed, calls = self.fixed(functions), {}
        for a, items in stubs.items():
            to = self.forward(a)
            if to and to[0] not in functions and self.where[0] <= to[0] < self.where[1]:
                j = bisect.bisect_left(fixed, (to[0],))
                fits = 0 < j < len(fixed) and any(fixed[j - 1][1] <= self.symbol(x[0]) <= fixed[j][1] for x in items)
                calls.setdefault(to[0], []).append((not fits, to[1], a))
        for t, rows in calls.items():
            if min(rows)[0]: continue
            a = min(rows)[2]
            functions[t] = functions.pop(a)
            stubs.pop(a)
            self.moved[a] = t
        fixed = self.fixed(functions)
        keys = {}
        for a, items in stubs.items():
            for x in items: keys.setdefault((p.type_image[self.m.methods[x[0]].declaring], self.symbol(x[0])), set()).add(a)
        ordered = {}
        for (image, key), at in keys.items(): ordered.setdefault(image, []).append((key, at))
        for rows in ordered.values(): rows.sort(key=lambda r: r[0])
        self.profiles, found, taken = {}, {}, {}
        for (low, first, one), (high, last, two) in zip(fixed, fixed[1:]):
            free = self.free(low, high, functions)
            if not free: continue
            if one == two and first <= last: rows = self.between(ordered.get(one, []), first, last)
            else: rows = self.between(ordered.get(one, []), first, '~') + self.between(ordered.get(two, []), '', last)
            pairs = []
            for t in free:
                mine = self.profile(t, False)
                for key, at in rows:
                    for a in at:
                        if a not in self.profiles: self.profiles[a] = self.profile(a, True)
                        s = self.like(mine, self.profiles[a])
                        if s > 0.4: pairs.append((s, t, key, a))
            pairs.sort(key=lambda r: (-r[0], r[1]))
            chosen = {}
            for s, t, key, a in pairs:  # the best first, as long as the order stays right
                if t in chosen or any(x[1] == a or (x[0] < key if u > t else x[0] > key) for u, x in chosen.items()): continue
                rival = max((r[0] for r in pairs if r[1] == t and r[3] != a and r[2] != key and not any(c[1] == r[3] for c in chosen.values())), default=0)
                if s < 0.55 and s - rival < 0.1: continue
                chosen[t] = key, a, s
            for t, (key, a, s) in chosen.items():
                if s > taken.get(a, (0, 0))[0]: taken[a] = s, t
        for a, (s, t) in taken.items(): found[t] = a
        for t, a in found.items():
            functions[t] = functions.pop(a)
            stubs.pop(a)
            self.moved[a] = t
        self.found = {t: (a, taken[a][0]) for t, a in found.items()}
        return stubs

    def between(self, rows, first, last):
        keys = [r[0] for r in rows]
        return rows[bisect.bisect_left(keys, first):bisect.bisect_right(keys, last)]

    def free(self, low, high, functions):
        """Starts of functions without a name between two addresses."""
        b, out = self.p.bin, []
        if high - low > 0x20000: return out
        at = low + (b.functions.get(low - b.base) or 1)
        at = at + 15 & ~15
        while at < high:
            size = b.functions.get(at - b.base)
            inside = bisect.bisect_right(b.function_starts, at - b.base) - 1
            start = b.function_starts[inside] if inside >= 0 else 0
            if not size and start + b.functions.get(start, 0) > at - b.base: at = (b.base + start + b.functions[start] + 15) & ~15; continue
            if at not in functions and b.data[b.at(at)] != 0xCC and (size or b.data[b.at(at) - 1] in (0xCC, 0xC3)): out.append(at)
            at = at + (size or 1) + 15 & ~15
        return out
