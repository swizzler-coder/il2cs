"""Exports struct layouts, prototypes and symbols for Ghidra, and the maps needed to turn its output back into C#."""
import json
import os
import re
import struct
from .stubs import Stubs, leaf_size
from .unwind import tables
from .program import (ARRAY, CLASS, FNPTR, GENERICINST, MVAR, PTR, SZARRAY, VALUETYPE, VAR, Type)

def untree(t):
    return ('def', t[1], tuple(map(untree, t[2]))) if t[0] == 'def' else (t[0], t[1]) if t[0] == 'prim' else (t[0], untree(t[1]))


JUMP = re.compile(rb'\x0F(?=[\x80-\x8F])|\xE8|\xE9')  # conditional jump, call, jump
# first bytes of C runtime functions that leave no other trace of their name
RUNTIME = {'modf': bytes.fromhex('48b9ffffffffffffff7f0f57d2f20f10d00f28d866490f7ed0498bc0'),
           'atanf': bytes.fromhex('4883ec280f57e448baffffffffffffff7ff30f5ae00f28cc66480f7e'),
           'fmodf': bytes.fromhex('f30f114424084883ec680f57d20f28e948b8ffffffffffffff7f0f28'),
           'atan2f': bytes.fromhex('48895c240848896c2410488974241848897c24204154415641574883')}
SIZE = {1: 0, 2: 1, 3: 2, 4: 1, 5: 1, 6: 2, 7: 2, 8: 4, 9: 4, 10: 8, 11: 8, 12: 4, 13: 8, 24: 8, 25: 8}
PRIM = {1: 'void', 2: 'bool', 3: 'wchar16', 4: 'sbyte', 5: 'byte', 6: 'short', 7: 'ushort', 8: 'int', 9: 'uint', 10: 'longlong',
        11: 'ulonglong', 12: 'float', 13: 'double', 24: 'longlong', 25: 'ulonglong'}
STATIC_FIELDS = 0xB8


def once(names):
    """C names for the fields of a type. A field may have the same name as one of a base class: it gets a number."""
    seen, out = set(), []
    for n in names:
        base = n = re.sub(r'\W', '_', n)
        k = 2
        while n in seen: n, k = '%s__%d' % (base, k), k + 1
        seen.add(n); out.append(n)
    return out


class Native:
    def __init__(self, program):
        self.open = {}
        self.usage_names = None
        self.p, self.m = program, program.meta
        self.names, self.structs, self.queue, self.tails = {}, {}, [], {}
        self.taken = {n: None for n in ('object', 'methodinfo', 'il2cppclass', 'il2cpptype', 'virtualinvokedata', 'system_string', 'code', 'void', *PRIM.values())}

    # ---- substitution of generic parameters ----------------------------------------------------
    def bind(self, t, cls, own):
        """Replace generic parameters; returns ('t', Type) or ('g', definition, args) trees."""
        if t.kind == VAR or t.kind == MVAR:
            g = self.m.genericParams[t.data]
            args = own if t.kind == MVAR else cls
            r = args[g.num] if g.num < len(args) else ('prim', 28)
            return ('ptr', r) if t.byref else r
        if t.kind == GENERICINST:
            d, inst = self.p.bin.u64(t.data), self.p.bin.u64(t.data, 1)
            r = ('def', self.p.generic_definition(d), tuple(self.bind(a._replace(byref=False), cls, own) for a in self.p.inst_args(inst)))
        elif t.kind in (CLASS, VALUETYPE): r = ('def', t.data, ())
        elif t.kind == SZARRAY: r = ('array', self.bind(self.p.type_at(t.data), cls, own))
        elif t.kind == ARRAY: r = ('marray', self.bind(self.p.type_at(self.p.bin.u64(t.data)), cls, own))
        elif t.kind == PTR: r = ('ptr', self.bind(self.p.type_at(t.data), cls, own))
        elif t.kind == FNPTR: r = ('prim', 24)
        elif t.kind == 14: r = ('prim', 14)
        else: r = ('prim', t.kind)
        return ('ptr', r) if t.byref else r

    def is_value(self, r):
        return r[0] == 'prim' and r[1] in SIZE or r[0] == 'ptr' or r[0] == 'def' and bool(self.m.types[r[1]].bits & 1)

    # ---- naming ---------------------------------------------------------------------------------
    def label(self, r):
        if r[0] == 'prim': return {14: 'string', 28: 'object'}.get(r[1]) or PRIM.get(r[1], 'object')
        if r[0] == 'ptr': return self.label(r[1]) + '_ptr'
        if r[0] == 'var': return 'object'
        if r[0] in ('array', 'marray'): return self.label(r[1]) + '_' + r[0]
        chain, i = [], r[1]
        while i is not None: chain.append(self.p.simple_name(i)); i = self.p.outer(i)
        ns = self.m.string(self.m.types[r[1]].ns)
        text = '_'.join(reversed(chain)) + ''.join('_' + self.label(a) for a in r[2])
        return re.sub(r'\W', '_', text)[:120]

    def clashes(self, name):
        """Every type X also owns the names X_c (its class) and X_s (its static fields)."""
        return name in self.taken or name + '_c' in self.taken or name + '_s' in self.taken or name[-2:] in ('_c', '_s') and name[:-2] in self.taken

    def struct(self, r):
        """Unique C name for a type, queued for layout."""
        if r not in self.names:
            base = name = self.label(r)
            if name[0].isdigit(): base = name = '_' + name
            n = 2
            while self.clashes(name.lower()): name, n = '%s__%d' % (base, n), n + 1
            self.taken[name.lower()] = r
            self.names[r] = name
            self.queue.append(r)
        return self.names[r]

    def ctype(self, r):
        if r[0] == 'prim': return PRIM[r[1]] if r[1] in PRIM else 'System_String*' if r[1] == 14 else 'Object*'
        if r[0] == 'var': return 'Object*'
        if r[0] == 'ptr': return 'void*' if r[1] == ('prim', 1) else self.ctype(r[1]) + '*'
        if r[0] == 'def':
            t = self.m.types[r[1]]
            if t.bits & 2: return '=' + self.struct(r)
            full = (self.m.string(t.ns), self.m.string(t.name)) if t.declaring < 0 else None
            if full == ('System', 'String'): return 'System_String*'
            if full == ('System', 'Object'): return 'Object*'
            if t.bits & 1 and full and full[0] == 'System':
                for k, n in ((2, 'Boolean'), (3, 'Char'), (4, 'SByte'), (5, 'Byte'), (6, 'Int16'), (7, 'UInt16'), (8, 'Int32'), (9, 'UInt32'), (10, 'Int64'),
                             (11, 'UInt64'), (12, 'Single'), (13, 'Double'), (24, 'IntPtr'), (25, 'UIntPtr'), (1, 'Void')):
                    if full[1] == n: return PRIM[k]
            return self.struct(r) + ('' if t.bits & 1 else '*')
        return self.struct(r) + '*'

    # ---- layout ---------------------------------------------------------------------------------
    def size_align(self, r):
        if r[0] == 'prim' and r[1] in SIZE: return SIZE[r[1]] or 1, SIZE[r[1]] or 1
        if r[0] == 'def' and self.m.types[r[1]].bits & 1:
            c = self.ctype(r).strip('=')
            for k, v in PRIM.items():
                if c == v: return SIZE[k], SIZE[k]
            size, align, _ = self.layout(r)
            return size, align
        return 8, 8

    def layout(self, r):
        """(size, alignment, [(offset, name, type, field index)]) of instance data, header included for classes."""
        if r in self.structs: return self.structs[r]
        t = self.m.types[r[1]]
        value = bool(t.bits & 1)
        self.structs[r] = (8, 8, [])  # guards against cycles
        if t.bits & 2:
            base = self.bind(self.p.type(t.element), r[2], ())
            s = self.size_align(base)
            self.structs[r] = (s[0], s[1], [(0, 'value__', base, -1)])
            return self.structs[r]
        rows, at, align = [], 0 if value else 16, 1 if value else 8
        if not value and t.parent >= 0:
            parent = self.bind(self.p.type(t.parent), r[2], ())
            if parent[0] == 'def':
                at, align, inherited = self.layout(parent)
                rows += inherited
                align = max(align, 8)
        generic = bool(r[2])
        for k in range(t.fieldCount):
            f = self.m.fields[t.fieldStart + k]
            ft = self.p.type(f.type)
            if ft.attrs & 0x50: continue
            b = self.bind(ft, r[2], ())
            size, al = self.size_align(b)
            offset = self.p.field_offset(r[1], k) if not generic else 0
            if generic or offset <= 0: offset = -(-at // al) * al
            elif value: offset -= 16
            rows.append((offset, self.m.string(f.name), b, t.fieldStart + k))
            at, align = max(at, offset + size), max(align, al)
        size = -(-at // align) * align  # Microsoft's compiler also pads a base class before the fields of its children
        if value:
            size = max(size, 1)
            if not generic:
                known = self.instance_size(r[1])
                if known: size = max(size, known)
        self.structs[r] = (size, align, rows)
        return self.structs[r]

    def instance_size(self, index):
        table = self.p.type_sizes[index]
        if not table: return 0
        import struct
        size = struct.unpack_from('<I', self.p.bin.data, self.p.bin.at(table))[0]
        return max(size - 16, 0)

    def statics(self, r):
        t, rows, at = self.m.types[r[1]], [], 0
        for k in range(t.fieldCount):
            f = self.m.fields[t.fieldStart + k]
            ft = self.p.type(f.type)
            if not ft.attrs & 0x10 or ft.attrs & 0x40: continue
            b = self.bind(ft, r[2], ())
            size, al = self.size_align(b)
            offset = self.p.field_offset(r[1], k) if not r[2] else 0
            if offset < 0: continue  # thread static
            if r[2]: offset = -(-at // al) * al
            rows.append((offset, self.m.string(f.name), b)); at = max(at, offset + size)
        return at, rows

    def thread_statics(self, r):
        """The [ThreadStatic] fields: they live in a block of their own, one behind the other."""
        t, rows, at = self.m.types[r[1]], [], 0
        for k in range(t.fieldCount):
            f = self.m.fields[t.fieldStart + k]
            ft = self.p.type(f.type)
            if not ft.attrs & 0x10 or ft.attrs & 0x40 or r[2] or self.p.field_offset(r[1], k) >= 0: continue
            b = self.bind(ft, r[2], ())
            size, al = self.size_align(b)
            offset = -(-at // al) * al
            rows.append((offset, self.m.string(f.name), b)); at = offset + size
        return rows

    def vtable(self, r):
        t, out = self.m.types[r[1]], []
        for slot in range(t.vtableCount):
            token = self.m.vtable[t.vtableStart + slot] & 0xFFFFFFFF
            kind, index = token >> 29, (token & 0x1FFFFFFF) >> 1
            if kind == 6: index = self.p.method_specs[index][0]
            out.append(index if kind in (3, 6) else self.abstract(r[1], slot))
        return out

    def abstract(self, index, slot):
        """The method that a class leaves to its children to write."""
        while index >= 0:
            t = self.m.types[index]
            if index not in self.open: self.open[index] = {x.slot: i for i, x in enumerate(self.m.methods[t.methodStart:t.methodStart + t.methodCount], t.methodStart) if x.flags & 0x400} if t.methodCount else {}
            if slot in self.open[index]: return self.open[index][slot]
            parent = self.bind(self.p.type(t.parent), (), ()) if t.parent >= 0 else ('',)
            index = parent[1] if parent[0] == 'def' else -1
        return -1

    # ---- functions ------------------------------------------------------------------------------
    def prototype(self, index, cls, own):
        x = self.m.methods[index]
        ret = self.ctype(self.bind(self.p.type(x.returns), cls, own))
        args = []
        if not x.flags & 0x10:
            owner = ('def', x.declaring, tuple(cls))
            args.append((self.ctype(owner).lstrip('=').rstrip('*') + '*' if self.is_value(owner) else self.ctype(owner), '__this'))
        for i in range(x.paramCount):
            row = self.m.parameters[x.paramStart + i]
            name = re.sub(r'\W', '_', self.m.string(row.name)) or 'p%d' % i
            while name in ('method', '__this', '__return_storage_ptr__') or any(name == n for _, n in args): name += '_'
            args.append((self.ctype(self.bind(self.p.type(row.type), cls, own)), name))
        args.append(('MethodInfo*', 'method'))
        return ret, args

    def box(self, args, items):
        """A stub is handed the boxed struct."""
        owners = [('def', self.m.methods[x[0]].declaring, tuple(x[1])) for x in items]
        for r in owners: self.boxes[self.struct(r) + '__Boxed'] = self.size_align(r)[0], self.ctype(r)
        return [(self.struct(owners[0]) + '__Boxed*' if len(set(owners)) == 1 else 'void*', args[0][1])] + list(args[1:])

    def merged(self, items):
        """Prototype for one address. Identical functions are folded by the linker, so types they disagree on become neutral."""
        all_ = [self.prototype(*x) for x in items[:200]]
        same = len({(self.m.methods[x[0]].declaring, x[0]) for x in items}) == 1
        if len(all_) == 1 or same: return all_[0] + (True,)
        longest = max(all_, key=lambda x: len(x[1]))[1]

        def pick(types):
            types = {t.lstrip('=') if len(set(types)) > 1 else t for t in types}
            if len(types) == 1: return types.pop()
            if all(t.endswith('*') for t in types): return 'void*'
            whole = [t for t in types if t in ('bool', 'byte', 'sbyte', 'short', 'ushort', 'int', 'uint', 'longlong', 'ulonglong', 'float', 'double')]
            return sorted(whole)[0] if whole else sorted(types)[0]
        returns = [x[0] for x in all_ if x[0] != 'void'] or ['void']
        args = [(pick([x[1][i][0] for x in all_ if i < len(x[1])]), 'a%d' % i) for i in range(len(longest))]
        return pick(returns), args, False

    def method_label(self, index, cls=(), own=()):
        x = self.m.methods[index]
        name = re.sub(r'\W', '_', self.m.string(x.name).lstrip('.'))
        return self.label(('def', x.declaring, tuple(cls))) + '$$' + name + ''.join('_' + self.label(a) for a in own)

    def extent(self, address):
        """Size of a function including the parts the compiler moved behind it."""
        import bisect
        b, i = self.p.bin, bisect.bisect_right(self.starts, address)
        limit = (self.starts[i] if i < len(self.starts) else address + 0x10000) - address
        size = b.functions.get(address - b.base, 0)
        if not size:  # leaf functions have no unwind record: they end where the next function or the padding starts
            limit = min(limit, 0x4000)
            j = bisect.bisect_right(b.function_starts, address - b.base)
            if j < len(b.function_starts): limit = min(limit, b.function_starts[j] + b.base - address)
            o = b.at(address)
            end = limit
            while end > 1 and b.data[o + end - 1] == 0xCC: end -= 1
            return leaf_size(b.data[o:o + end])
        while size < limit:  # follow directly adjacent chunks, skipping alignment padding
            gap = 0
            while gap < 16 and b.data[b.at(address) + size + gap] == 0xCC: gap += 1
            more = b.functions.get(address - b.base + size) or b.functions.get(address - b.base + size + gap)
            if not more or size + gap >= limit: break
            size += (0 if b.functions.get(address - b.base + size) else gap) + more
        return min(size, limit)

    def parts(self, address):
        """Start addresses of a function's own code and of the pieces the compiler moved elsewhere."""
        return [address] + [self.p.bin.base + r for r in self.p.bin.pieces.get(address - self.p.bin.base, ())]

    def targets(self, address, limit=0x200):
        """Functions called or jumped to directly, and text referred to, by the code at an address."""
        import struct
        b = self.p.bin
        o, out, text = b.at(address), [], []
        if o is None: return out, text
        size = min(b.functions.get(address - b.base, 0x20), limit)
        code = b.data[o:o + size]
        for k in range(len(code) - 4):
            if code[k] in (0xE8, 0xE9):
                t = address + k + 5 + struct.unpack_from('<i', code, k + 1)[0]
                if b.at(t) is not None: out.append(t)
                if code[k] == 0xE9 and k < 16: break
            elif k + 7 <= len(code) and code[k] in (0x48, 0x4C) and code[k + 1] == 0x8D and code[k + 2] & 0xC7 == 5:
                q = b.at(address + k + 7 + struct.unpack_from('<i', code, k + 3)[0])
                if q is not None: text.append(b.data[q:q + 40].split(b'\0')[0])
        return out, text

    def follow(self, address):
        """The address and everything it forwards to through plain jumps."""
        import struct
        b, out = self.p.bin, [address]
        for _ in range(4):
            o = b.at(out[-1])
            if o is None: return out[:-1] or [address]
            skip = next((k for k in (0, 2, 3) if b.data[o + k] == 0xE9 and b.data[o:o + k] in (b'', b'\x8B\xD2', b'\x48\x8B\xCA')), None)
            if skip is None: break
            out.append(out[-1] + skip + 5 + struct.unpack_from('<i', b.data, o + skip + 1)[0])
        return out

    def name_helpers(self, stops, addresses):
        """Finds the runtime functions that generated code relies on: {address: (name, return type, arguments)}."""
        counts, found, b = dict(self.call_counts), {}, self.p.bin
        if self.p.old:
            for t, n in self.method_init(addresses).items(): found[t] = ('init_metadata', 'void', ['uint index']); counts.pop(t, None)
        for t, n in self.metadata_init(addresses).items():  # named separately
            if n > 0.8 * counts.get(t, 0): counts.pop(t, None)
        import struct
        named, exports = {}, b.exports()
        places = sorted(a for name, a in exports.items() if name.startswith(('il2cpp_', 'mono_')))
        runtime = (places[len(places) // 10] - 0x8000, places[len(places) * 9 // 10] + 0x60000) if places else (0, 0)  # exports folded elsewhere are outliers
        separate = any(x[0] == 'il2cpp' for x in b.sections)
        if separate:  # generated code has its own section, so the runtime ends where the first one does
            for _, va, n, _, _, _ in b.sections:
                if b.base + va <= places[len(places) // 2] < b.base + va + n: runtime = (runtime[0], b.base + va + n)
        self.runtime, wide = runtime, (b.base if separate else runtime[0], runtime[1])  # small helpers can stand far in front of the rest
        for name, a in exports.items():
            for t in [a] + (self.targets(a, 0x20)[0][:1]): named.setdefault(t, set()).add(name)
        exported = {'il2cpp_object_new': ('object_new', 'Object*', ['Il2CppClass* klass']),
                    'il2cpp_runtime_class_init': ('class_init', 'void', ['Il2CppClass* klass']),
                    'il2cpp_array_new_specific': ('array_new', 'void*', ['Il2CppClass* klass', 'uint length']),
                    'il2cpp_array_new_full': ('array_new_full', 'void*', ['Il2CppClass* klass', 'ulonglong* lengths', 'void* bounds']),
                    'il2cpp_value_box': ('box', 'Object*', ['Il2CppClass* klass', 'void* value']),
                    'il2cpp_raise_exception': ('raise_exception', 'void', ['void* exception', 'MethodInfo* method']),
                    'il2cpp_object_unbox': ('unbox', 'void*', ['Object* value']),
                    'il2cpp_object_isinst': ('isinst', 'void*', ['void* value', 'Il2CppClass* klass'])}
        for t in counts:
            for candidate in self.follow(t):
                for name in named.get(candidate, ()):
                    if name in exported and t not in found: found[t] = exported[name]
        for t, n in counts.items():
            if t in found or n < 3: continue
            o, size = b.at(t), b.functions.get(t - b.base, 0x40)
            real = self.follow(t)[-1]
            q, length = b.at(real), b.functions.get(real - b.base, 0x40)
            code = b.data[q:q + min(length, 0x90)]
            if length <= 0x90 and b'\xFF\x7F\x00\x00' in code and any(x + b'\x12' in code for x in (b'\xE8', b'\xE9', b'\xEA', b'\xEB')):
                found[t] = ('write_barrier', 'void', ['void* field', 'void* value']); continue
            if size > 0x70 or not wide[0] <= t <= wide[1]: continue
            whole = b.data[o:o + size]
            if re.match(rb'\x48\x83\xEC\x28\x48\x8B\xC2\x48\x85\xD2\x74', whole): found[t] = ('array_check', 'void', ['void* array', 'void* value']); continue
            if re.match(rb'\x48\x83\xEC\x28\x48\x85\xC9\x74.\x48\x83\xC4\x28\xC3', whole, re.S): found[t] = ('null_check', 'void', ['void* value', 'void* trace']); continue
            if re.match(rb'\x48\x83\xEC\x28\x3B\x51\x18\x73.\x4C\x89\x44\xD1\x20', whole, re.S): found[t] = ('array_set', 'void', ['void* array', 'uint index', 'void* value']); continue
            if code.startswith(b'\xF0\x83\x0C\x24\x00\xC3'): found[t] = ('memory_barrier', 'void', []); continue
            if re.match(rb'\x8B\x89..\x00\x00\xE9', whole, re.S): found[t] = ('thread_statics', 'void*', ['Il2CppClass* klass']); continue
            if self.p.layout['flags'] and re.match(rb'(?:\x40?\x53)\x48\x83\xEC.(?:\x48\xC7\x44\x24.\xFE\xFF\xFF\xFF)?\x48\x8B\xD9\xF6\x81' + re.escape(struct.pack('<I', self.p.layout['flags'] - 1)), whole, re.S): found[t] = ('class_setup', 'void', ['Il2CppClass* klass']); continue
            if size > 0x60 and not self.p.old or not runtime[0] <= t <= runtime[1] and not self.p.old: continue
            returns = any(whole[k] == 0xC3 and (0x58 <= whole[k - 1] <= 0x5F or whole[k - 4:k - 1] == b'\x48\x83\xC4') for k in range(4, size))
            if b.functions.get(t - b.base) and not returns and whole[-1] == 0xCC and whole[-6] == 0xE8: stops.add(t)
            seen, layer = {t}, [t]
            for _ in range(5):
                texts = [x for a in layer for x in self.targets(a)[1]]
                hit = next((k for k in (b'NullReferenceException', b'IndexOutOfRangeException', b'InvalidCastException', b'DivideByZeroException',
                                        b'ArrayTypeMismatchException', b'OverflowException') if k in texts), None)
                if hit:
                    if t in stops: found[t] = ('raise_' + hit.decode(), 'void', [])
                    elif runtime[0] <= real <= runtime[1]: found[t] = ('new_' + hit.decode(), 'void*', [])
                    break
                layer = [x for a in layer for x in self.targets(a)[0] if x not in seen][:12]
                seen.update(layer)
        casts, kinds = {}, {a for a, k, _ in self.p.usages() if k == 'type'}
        for a in addresses:  # calls that load a class into the second argument
            o = b.at(a)
            code = b.data[o:o + self.extent(a)]
            for match in re.finditer(rb'\x48\x8B\x15(....)(?:\x48\x8B.|\x49\x8B.)?\xE8(....)', code, re.S):
                if a + match.start() + 7 + struct.unpack('<i', match[1])[0] in kinds:
                    t = a + match.end() + struct.unpack('<i', match[2])[0]
                    casts[t] = casts.get(t, 0) + 1
        for t, n in sorted(casts.items(), key=lambda x: -x[1]):
            if t not in found and t not in stops and runtime[0] <= t <= runtime[1] and n >= 10:
                found[t] = ('isinst', 'void*', ['void* value', 'Il2CppClass* klass']); break
        for _ in range(2):  # functions that only pass on to another one
            for t in counts:
                if t in found or not b.at(t): continue
                code = b.data[b.at(t):b.at(t) + 16]
                to = t + 5 + struct.unpack_from('<i', code, 1)[0] if code[0] == 0xE9 else t + 9 + struct.unpack_from('<i', code, 5)[0] if code[:5] == b'\x48\x83\xEC\x28\xE8' and code[9] == 0xCC else None
                if to in found and wide[0] <= t <= wide[1]: found[t] = found[to]
        left = [t for t in stops if t not in found and runtime[0] <= t <= runtime[1]]
        if left:  # the only one that is handed an exception object
            with_argument = [t for t in left if b.functions.get(t - b.base, 0) > 0x10]
            if with_argument: found[max(with_argument, key=counts.get)] = ('raise_exception', 'void', ['void* exception', 'MethodInfo* method'])
            left = [t for t in left if t not in found]
            if left: found[max(left, key=counts.get)] = ('rethrow', 'void', ['void* exception'])
        for t in counts:  # block fill and copy of the C runtime
            if t in found or not b.at(t): continue
            for real in self.follow(t):
                code = b.data[b.at(real):b.at(real) + 0x20]
                if b'\x49\xBB\x01\x01\x01\x01\x01\x01\x01\x01' in code: found[t] = ('memset', 'void*', ['void* to', 'int value', 'ulonglong size'])
                elif code[:6] in (b'\x48\x8B\xC1\x4C\x8D\x15', b'\x48\x8B\xC1\x49\x83\xF8') or code[:3] == b'\x4C\x8B\xD9' and b'\x49\x83\xF8\x10' in code:
                    found[t] = ('memmove', 'void*', ['void* to', 'void* from', 'ulonglong size'])
        for t in counts:
            if t in found or not b.at(t): continue
            o = b.at(t)
            code = b.data[o:o + 0x30]
            name = next((k for k, v in RUNTIME.items() if code.startswith(v) or code[0x20:].startswith(v[:16])), None) if runtime[0] <= t <= runtime[1] or not separate else None
            if code[:2] == b'\x83\x3D' and code[7:9] == b'\x0F\x8D':  # floor and ceil pick a single rounding instruction when the processor has it
                q = b.at(t + 13 + struct.unpack_from('<i', code, 9)[0])
                fast = b.data[q:q + 6] if q else b''
                if fast[:3] == b'\x66\x0F\x3A' and fast[3] in (10, 11) and fast[5] & 3 in (1, 2): name = ('floor' if fast[5] & 3 == 1 else 'ceil') + ('f' if fast[3] == 10 else '')
            if b'\xB9\xFF\x07\x00\x00' in code and b'\x48\xBA' + b'\xFF' * 7 + b'\x7F' in code and b'\xF3\x0F\x5A\xF9' in b.data[o:o + 0x50]: name = 'atan2f'
            half = re.match(rb'\x48\x83\xEC\x38\x0F\x29\x74\x24\x20\x48\x8D\x54\x24.\x0F\x28\xF0(?:\x0F\x57\xC9\x0F\x2F\xF1)?(\x0F\x57\xC0\xF3\x0F\x5A\xC6)?(?:\x72.)?\xE8', code, re.S)
            if half: found[t] = ('math_ROUND', *(('float', ['float x']) if half[1] else ('double', ['double x']))); continue  # halves go to the even number
            if name:
                kind = 'float' if name.endswith('f') and name != 'modf' else 'double'
                found[t] = ('math_' + name, kind, [kind + ' x'] + (['double* whole'] if name == 'modf' else [kind + ' y'] if name in ('fmodf', 'atan2f') else []))
        maths = (b'sqrt', b'sqrtf', b'sinf', b'cosf', b'tanf', b'asinf', b'acosf', b'atanf', b'atan2f', b'powf', b'expf', b'logf', b'log10f', b'fmodf', b'sin', b'cos',
                 b'tan', b'asin', b'acos', b'atan', b'atan2', b'pow', b'exp', b'log', b'log10', b'fmod', b'floorf', b'ceilf', b'floor', b'ceil')
        for t in counts:
            if t in found: continue
            if not runtime[0] <= t <= runtime[1]: continue
            seen, layer, texts = {t}, [t], []
            for _ in range(4):  # the library reports errors with the function's own name
                texts += [x for a in layer for x in self.targets(a, 0x900)[1] if x in maths]
                if texts: break
                layer = [x for a in layer for x in self.targets(a, 0x900)[0] if x not in seen and runtime[0] <= x <= runtime[1]][:20]
                seen.update(layer)
            if texts:
                name = texts[0].decode()
                kind = 'float' if name.endswith('f') else 'double'
                found[t] = ('math_' + name, kind, [kind + ' x'] + ([kind + ' y'] if name.rstrip('f') in ('atan2', 'pow', 'fmod') or name == 'fmodf' else []))
        places = {'System.Math': 'Math', 'System.MathF': 'MathF', 'UnityEngine.Mathf': 'Mathf'}
        for i, x in enumerate(self.m.methods):  # the managed maths methods are thin wrappers, which names what they call
            owner = places.get(self.p.full_name(x.declaring))
            a = self.p.method_address(i) if owner else 0
            if not a or x.paramCount > 2: continue
            types = [self.ctype(self.bind(self.p.type(t), (), ())) for t in [x.returns] + [self.m.parameters[x.paramStart + k].type for k in range(x.paramCount)]]
            if any(t not in ('float', 'double') for t in types) or len(types) < 2: continue
            if self.m.string(x.name) not in ('Sin', 'Cos', 'Tan', 'Asin', 'Acos', 'Atan', 'Atan2', 'Sinh', 'Cosh', 'Tanh', 'Sqrt', 'Pow', 'Exp', 'Log', 'Log10', 'Ceiling', 'Floor'): continue
            for t in self.targets(a, 0x60)[0]:
                if t in counts and (t not in found or found[t][0].startswith('math_') and found[t][0].count('_') == 1) and runtime[0] <= t <= runtime[1]:
                    found[t] = ('math_%s_%s' % (owner, self.m.string(x.name)), types[0], ['%s x%d' % (c, k) for k, c in enumerate(types[1:])])
        for t in counts:
            if t in found or not b.at(t): continue
            o = b.at(t)
            code = b.data[o:o + b.functions.get(t - b.base, 0x40)]
            if code.startswith(b'\x48\x83\xEC\x10\x4C\x89\x14\x24\x4C\x89\x5C\x24\x08\x4D\x33\xDB'): found[t] = ('stack_probe', '', [])
            elif self.p.layout['flags'] and len(code) < 0xA0 and re.search(rb'\xF6[\x80-\x87]' + re.escape(struct.pack('<I', self.p.layout['flags'])) + rb'\x08', code) and struct.pack('<I', self.p.layout['vtable']) in code:
                found[t] = ('interface_lookup', 'void*', ['Object* value', 'Il2CppClass* klass', 'uint slot'])
            elif code.startswith(b'\x4C\x8B\xC1\x48\x85\xC9\x75\x03\x33\xC0\xC3\x48\x8B\x01\x0F\xB6\x8A' + struct.pack('<I', self.p.layout['depth'])): found[t] = ('isinst', 'void*', ['void* value', 'Il2CppClass* klass'])
            elif b'\xF0\x48\x0F\xB1\x11' in code[:0x18]: found[t] = ('compare_exchange', 'void*', ['void* place', 'void* value', 'void* expected'])
            elif runtime[0] <= t <= runtime[1] and len(code) < 0x50 and re.search(rb'\x48\x83\xBB..\x00\x00\x00\x75.\x48\x8B\xC3', code, re.S): found[t] = ('class_setup', 'Il2CppClass*', ['Il2CppClass* klass'])
            elif runtime[0] <= t <= runtime[1] and re.fullmatch(rb'\x40\x53\x48\x83\xEC\x20\x48\x8B\xD9\xE8....\x48\x8B\xC3\x48\x83\xC4\x20\x5B\xC3', code, re.S): found[t] = ('method_setup', 'MethodInfo*', ['MethodInfo* target'])
        for t, n in counts.items():
            if t in found: continue
            o = b.at(t)
            code = b.data[o:o + b.functions.get(t - b.base, 0x40)]
            if b'\xB0\x00\x00\x00' in code and struct.pack('<I', self.p.layout['offsets']) in code and len(code) < 0x120: found[t] = ('interface_invoke', 'ulonglong', ['ulonglong a', 'ulonglong b', 'ulonglong c', 'ulonglong d'])
            elif (len(code) <= 0x90 or len(code) <= 0x240 and re.search(rb'\x44\x0F\xB7[\xD1\xD2\xD9\xDA]', code[:0x40]) and not self.targets(t)[0]) and re.search(rb'\x0F\xB7', code) and re.search(rb'\x48?\xFF[\xA0-\xA7\x90-\x97].?' + re.escape(struct.pack('<I', self.p.layout['vtable'])), code, re.S) \
                    and struct.pack('<I', self.p.layout['vtable'] + 8) in code: found[t] = ('virtual_invoke', 'ulonglong', ['ulonglong a', 'ulonglong b', 'ulonglong c', 'ulonglong d'])
        for t in [t for t, v in found.items() if v[0] == 'interface_invoke']:
            for x in self.targets(t)[0]:
                if x in counts and x not in found and runtime[0] <= x <= runtime[1]: found[x] = ('interface_lookup', 'void*', ['Object* value', 'Il2CppClass* klass', 'uint slot'])
        return found

    def by_method_argument(self, targets, functions):
        """Inline copies of generic methods are still handed the method they stand for: {address: (index, class arguments, own arguments)}."""
        import struct
        b, votes = self.p.bin, {}
        metas = {a: (k, i) for a, k, i in self.p.usages() if k in ('method', 'methodspec')}
        for a in functions:
            for q in self.parts(a):
                if b.at(q) is None: continue
                code = b.data[b.at(q):b.at(q) + (b.functions.get(q - b.base) or self.extent(q))]
                last = None
                for k in range(len(code) - 6):
                    if code[k] in (0x48, 0x4C) and code[k + 1] == 0x8B and code[k + 2] & 0xC7 == 5:
                        m = metas.get(q + k + 7 + struct.unpack_from('<i', code, k + 3)[0])
                        if m: last = (k, m)
                    elif code[k] in (0xE8, 0xE9):
                        t = q + k + 5 + struct.unpack_from('<i', code, k + 1)[0]
                        if t in targets:
                            if last and k - last[0] < 80: votes.setdefault(t, {}).setdefault(last[1], []).append(1)
                            last = None
        out = {}
        for t, v in votes.items():
            best = sorted(((len(n), m) for m, n in v.items()), reverse=True)
            specs = []
            for n, (kind, i) in best:
                index, c, o = (i, [], []) if kind == 'method' else self.p.spec(i)
                specs.append((index, tuple(self.bind(x, (), ()) for x in c), tuple(self.bind(x, (), ()) for x in o)))
            if len({s[0] for s in specs}) == 1: out[t] = specs
        return out

    def lookalikes(self, targets, functions):
        """Copies whose inlining differs a little from the method they stand for, compared by runs of code bytes."""
        b, sizes, out = self.p.bin, {}, {}
        def grams(a, n):
            code = b.data[b.at(a):b.at(a) + n]
            return {code[k:k + 5] for k in range(len(code) - 4)}
        for a in functions:
            n = b.functions.get(a - b.base)
            if n and n >= 0x30: sizes.setdefault(n >> 4, []).append((a, n))
        for t in targets:
            n = b.functions.get(t - b.base)
            if not n or n < 0x60: continue
            mine, best = grams(t, n), []
            for k in range((n >> 4) - 6, (n >> 4) + 7):
                for a, size in sizes.get(k, ()):
                    if abs(size - n) * 5 > n: continue
                    other = grams(a, size)
                    best.append((len(mine & other) / max(1, len(mine | other)), a))
            best.sort(reverse=True)
            if best and best[0][0] > 0.62: out[t] = best[0]
        return out

    def shape(self, index, cls=()):
        """How a method takes its arguments, without naming classes: 'return,arg,arg'. Enough to get calls through pointers right."""
        x = self.m.methods[index]
        out, head = [], []
        for t in [x.returns] + [self.m.parameters[x.paramStart + i].type for i in range(x.paramCount)]:
            b = self.bind(self.p.type(t), cls, ())
            if b[0] == 'prim' and b[1] in PRIM or b == ('prim', 1): out.append(PRIM.get(b[1], 'void'))
            elif not self.is_value(b) or b[0] == 'ptr': out.append('void*')
            else: out.append({1: 'byte', 2: 'ushort', 4: 'uint', 8: 'ulonglong'}.get(self.size_align(b)[0], 'void*' if len(out) else 'hidden'))
        if out[0] == 'hidden': head, out[0] = ['void*'], 'void*'
        return ','.join([out[0]] + head + ['void*'] + out[1:] + ['void*'])

    def features(self, address):
        """What a function refers to: lazily resolved names, constants and the functions it calls."""
        import struct
        b, out = self.p.bin, set()
        size = b.functions.get(address - b.base) or self.extent(address)
        o = b.at(address)
        code = b.data[o:o + size]
        if self.usage_names is None: self.usage_names = {a: (k, i) for a, k, i in self.p.usages()}
        for k in range(len(code) - 6):
            if code[k + 1 if code[k] & 0xF0 == 0x40 else k] in (0x8B, 0x8D) and code[k + (2 if code[k] & 0xF0 == 0x40 else 1)] & 0xC7 == 5:
                j = k + (3 if code[k] & 0xF0 == 0x40 else 2)
                if j + 4 <= len(code):
                    u = self.usage_names.get(address + j + 4 + struct.unpack_from('<i', code, j)[0])
                    if u: out.add(u)
            if code[k] == 0x0F and code[k + 1] in (0x10, 0x28, 0x2F, 0x2E, 0x54, 0x57, 0x58, 0x59, 0x5C, 0x5E, 0x5A) and code[k + 2] & 0xC7 == 5 and k + 7 <= len(code):
                t = address + k + 7 + struct.unpack_from('<i', code, k + 3)[0]
                q = b.at(t)
                if q: out.add(('const', b.data[q:q + 4]))
        for t in self.targets(address, size)[0]:
            for r in self.follow(t)[-1:]: out.add(('call', r))
        return out

    def pointers(self, address):
        """Which argument registers a function starts reading memory through."""
        b = self.p.bin
        code, out = b.data[b.at(address):b.at(address) + 0x60], set()
        for k in range(len(code) - 4):
            if code[k] == 0x0F and code[k + 1] in (0x10, 0x28) or code[k] == 0x8B:
                modrm = code[k + (2 if code[k] == 0x0F else 1)]
                if modrm >> 6 != 3 and modrm & 7 in (1, 2) and not (code[k - 1] & 0xF0 == 0x40 and code[k - 1] & 1): out.add(modrm & 7)
        return out

    def related(self, targets, functions):
        """Inline copies of small library methods, recognised by everything they refer to."""
        mine = {t: self.features(t) for t in targets}
        mine = {t: f for t, f in mine.items() if sum(k[0] != 'call' for k in f) >= 2}
        want, out = set().union(*mine.values()) if mine else set(), {}
        b = self.p.bin
        limit = max([b.functions.get(t - b.base) or 0x200 for t in mine] + [0]) * 2
        basic = re.compile(r'UnityEngine\.(Vector\d\w*|Quaternion|Mathf|Color\w*|Matrix4x4|Bounds|Ray|Plane|Rect|LayerMask|Object|Transform|GameObject|Component)$|System\.(Math|MathF|String|Char|Int32|Single|Double|Boolean|DateTime|TimeSpan)$|Unity\.Mathematics\.\w+$')
        plain = [a for a, items in functions.items() if len(items) == 1 and not items[0][1] and not items[0][2] and (b.functions.get(a - b.base) or 0) <= limit]
        plain = [a for a in plain if basic.match(self.p.full_name(self.m.methods[functions[a][0][0]].declaring))]
        plain.sort(key=lambda a: b.functions.get(a - b.base) or 0)
        for a in plain:
            size = b.functions.get(a - b.base)
            if not size or size < 0x20: continue
            f = None
            for t, g in mine.items():
                s = b.functions.get(t - b.base) or self.extent(t)
                if not 0.5 < size / s < 2: continue
                if f is None:
                    f = self.features(a)
                    if not f & want: break
                score = len(f & g) / len(f | g) if self.pointers(a) == self.pointers(t) else 0
                if score > max(0.79, out.get(t, (0, 0))[0]): out[t] = (score, a)
        return out

    def twins(self, functions, skip):
        """Copies of methods the compiler emitted again as inline helpers: {address: method entry}."""
        import struct
        b, by_size, out = self.p.bin, {}, {}
        for a in functions:
            size = b.functions.get(a - b.base)
            if size: by_size.setdefault(size, []).append(a)
        data = [(b.base + va, b.base + va + n) for _, va, n, _, _, flags in b.sections if flags & 0x80000000]
        names = {a: (k, i) for a, k, i in self.p.usages()}
        for t in self.call_counts:
            if t in functions or t in skip: continue
            size = b.functions.get(t - b.base)
            if not size or size < 12: continue
            code, best = b.data[b.at(t):b.at(t) + size], []
            for a in by_size.get(size, ()):
                other = b.data[b.at(a):b.at(a) + size]
                if code[:2] != other[:2]: continue
                k, flags = 0, 0
                while k < size:
                    if code[k] == other[k]: k += 1; continue
                    for start in range(k, max(-1, k - 4), -1):  # a relative reference to the same place
                        if start + 4 <= size:
                            x, y = struct.unpack_from('<i', code, start)[0], struct.unpack_from('<i', other, start)[0]
                            if x - y == a - t: break
                    else:  # each copy owns a private "already initialised" flag
                        start = next((s for s in range(k, max(-1, k - 4), -1) if s + 4 <= size and all(
                            any(lo <= at + s + 4 + struct.unpack_from('<i', c, s)[0] < hi for lo, hi in data) and at + s + 4 + struct.unpack_from('<i', c, s)[0] not in names for at, c in ((t, code), (a, other)))), None)
                        flags += 1
                        if start is None or flags > 6: break
                    k = start + 4
                else: best.append(a)
            if best: out[t] = best[0]
        return out

    def metadata_init(self, addresses):
        """{target: calls that pass the address of a lazily resolved global}"""
        import struct
        b, out, kinds = self.p.bin, {}, {a for a, _, _ in self.p.usages()}
        for a in addresses:
            o = b.at(a)
            code = b.data[o:o + self.extent(a)]
            i = code.find(b'\x48\x8D\x0D')
            while i >= 0 and i + 12 <= len(code):
                if code[i + 7] == 0xE8 and a + i + 7 + struct.unpack_from('<i', code, i + 3)[0] in kinds:
                    t = a + i + 12 + struct.unpack_from('<i', code, i + 8)[0]
                    out[t] = out.get(t, 0) + 1
                i = code.find(b'\x48\x8D\x0D', i + 1)
        return out

    def method_init(self, addresses):
        """{target: calls} of the function that prepares all the globals of a method, by the number of the method."""
        b, out = self.p.bin, {}
        for a in addresses:
            o = b.at(a)
            for m in re.finditer(rb'(?:\x8B\x0D|\xB9)....\xE8(....)\xC6\x05....\x01', b.data[o:o + self.extent(a)], re.S):
                t = a + m.end(1) + struct.unpack('<i', m[1])[0]
                out[t] = out.get(t, 0) + 1
        return {t: n for t, n in out.items() if n >= 5}

    def calls(self, addresses):
        """Targets called from the given functions, and those that never return (always followed by int3)."""
        import struct
        b, seen, stop = self.p.bin, {}, {}
        executable = [(va, n) for _, va, n, _, _, flags in b.sections if flags & 0x20000000]
        for a in addresses:
            own = [(q, self.extent(q) if b.functions.get(q - b.base) is None else b.functions[q - b.base]) for q in self.parts(a)]
            for start, size in own:
                o = b.at(start)
                code = b.data[o:o + size]
                for match in JUMP.finditer(code):
                    i = match.start()
                    n = 6 if code[i] == 0x0F else 5
                    if i + n > size: break
                    target = start + i + n + struct.unpack_from('<i', code, i + n - 4)[0]
                    if target % 16 or not any(va <= target - b.base < va + k for va, k in executable): continue
                    if code[i] != 0xE8:
                        if any(q <= target < q + k for q, k in own): continue
                        self.tails[start + i] = target
                    if code[i] != 0x0F: seen[target] = seen.get(target, 0) + 1
                    if code[i] == 0xE8 and b.data[o + i + 5] == 0xCC: stop[target] = stop.get(target, 0) + 1
        self.call_counts = seen
        return seen, {t for t, n in stop.items() if n >= 3 and n >= 0.9 * seen[t]}

    def builtin_(self):
        if not hasattr(self, 'known_classes'): self.known_classes = self.builtin()
        return self.known_classes

    def builtin(self):
        """{address: type} of the globals where the runtime keeps the classes it needs itself."""
        d, base, out = self.p.bin.data, self.p.bin.base, {}
        names = {'Object': 28, 'Void': 1, 'Boolean': 2, 'Char': 3, 'SByte': 4, 'Byte': 5, 'Int16': 6, 'UInt16': 7, 'Int32': 8, 'UInt32': 9, 'Int64': 10, 'UInt64': 11, 'Single': 12, 'Double': 13, 'String': 14, 'IntPtr': 24, 'UIntPtr': 25}
        text = {}
        for n, k in names.items():
            for a in self.p.bin.find(b'\0' + n.encode() + b'\0', 1): text[a + 1] = ('prim', k)
        for _, va, _, raw, size, flags in self.p.bin.sections:
            if not flags & 0x20000000: continue
            i = d.find(b'\x4c\x8d\x05', raw, raw + size)  # lea r8, [name]
            while i >= 0:
                here = base + va + i - raw
                t = text.get(here + 7 + struct.unpack_from('<i', d, i + 3)[0])
                if t:
                    k = d.find(b'\x48\x89\x05', i + 7, i + 60)  # mov [global], rax
                    if k >= 0: out.setdefault(here + k - i + 7 + struct.unpack_from('<i', d, k + 3)[0], t)
                i = d.find(b'\x4c\x8d\x05', i + 3, raw + size)
        return out

    def sharing(self, item):
        """0 for plain methods and code shared by all classes, 1 for code made for certain structs, 2 for code that works with any size."""
        args = item[1] + item[2]
        if all(a == ('prim', 28) or a[0] == 'var' for a in args): return 0
        return 2 if any(a[0] == 'def' and 'FullySharedGeneric' in self.m.string(self.m.types[a[1]].name) for a in args) else 1

    def preference(self, item):
        """Which instance of a generic method reads best: one for all classes, then one for a plain number."""
        args = item[1] + item[2]
        return self.sharing(item), sum(a[0] != 'prim' for a in args), sum(a[0] == 'def' and self.p.type_image[a[1]] == self.p.type_image[0] for a in args), repr(args)

    def caught(self, handler):
        """Where the parent's frame receives the exception: (slot, counter), -1 when it does not."""
        o = self.p.bin.at(handler)
        code = self.p.bin.data[o:o + (self.p.bin.functions.get(handler - self.p.bin.base) or 0x80)]
        wide = lambda k, n: struct.unpack_from('<i', code, k)[0] if n == 4 else struct.unpack_from('<b', code, k)[0]
        x = re.search(rb'\x48\x89(?:\x44\xCD(.)|\x84\xCD(....))\xFF(?:\x45(.)|\x85(....))', code, re.S)  # stack of active exceptions
        if x:
            k = 1 if x[1] else 2
            c = 3 if x[3] else 4
            return wide(x.start(k), 1 if k == 1 else 4), wide(x.start(c), 1 if c == 3 else 4)
        x = re.search(rb'\x48\x8B\x03\x48\x89(?:\x45(.)|\x85(....))\x48\x8B\x10', code, re.S)  # Unity 2018: kept first, then its class is tested
        frame = re.search(rb'\x48\x8D(?:\x6A(.)|\xAA(....))', code, re.S)
        if x and frame: return (wide(x.start(1), 1) if x[1] else wide(x.start(2), 4)) + (wide(frame.start(1), 1) if frame[1] else wide(frame.start(2), 4)), -1
        end = code.find(b'\xC3') + 1
        if end and b'\xE8' not in code[:end]:
            x = re.search(rb'\x48\x89(?:[\x45\x4D\x55](.)|[\x85\x8D\x95](....))', code[:end], re.S)
            frame = re.search(rb'\x48\x8D(?:\x6A(.)|\xAA(....))', code[:end], re.S)
            if frame: frame = wide(frame.start(1), 1) if frame[1] else wide(frame.start(2), 4)
            return ((wide(x.start(1), 1) if x[1] else wide(x.start(2), 4)) + (frame or 0), -1) if x else (-1, -1)
        x = re.search(rb'\x74.\x48\x89(?:\x45(.)|\x85(....))', code, re.S)
        return (wide(x.start(1), 1) if x[1] else wide(x.start(2), 4), -1) if x else (-1, -1)

    def generic_default(self, container):
        """Shared generic code is compiled for object arguments."""
        return tuple(('prim', 28) for _ in self.p.generic_names(container))

    def export(self, folder, assemblies):
        os.makedirs(folder, exist_ok=True)
        m, p = self.m, self.p
        functions, wanted, taken = {}, [], {}

        def add(address, index, cls, own):
            functions.setdefault(address, []).append((index, cls, own))
        for i in range(len(m.methods)):
            a = p.method_address(i)
            if a:
                cls = self.generic_default(m.types[m.methods[i].declaring].container)
                add(a, i, cls, self.generic_default(m.methods[i].container))
        for a, i, cls, own in p.generic_methods():
            add(a, i, tuple(self.bind(t, (), ()) for t in cls), tuple(self.bind(t, (), ()) for t in own))
        chosen = {i for i, image in enumerate(m.images) if m.string(image.name)[:-4] in assemblies}
        symbols = {}
        inside = lambda items: any(p.type_image[m.methods[x[0]].declaring] in chosen for x in items)
        self.starts = sorted(set(functions) | set(p.generic_pointers))
        self.boxed, self.boxes = set(), {}
        if p.stubbed():
            stubs = Stubs(self)
            self.boxed = set(stubs.resolve(functions))
            with open(os.path.join(folder, 'stubs.tsv'), 'w', newline='\n') as f:
                for a, t in sorted(stubs.moved.items()): f.write('%X\t%X\n' % (a, t))
                for a in sorted(self.boxed): f.write('%X\t0\n' % a)
            self.starts = sorted(set(functions) | set(p.generic_pointers))
        code = [a for a, items in functions.items() if inside(items) and p.bin.at(a)]
        called, stops = self.calls(code)
        named = self.name_helpers(stops, code)
        scanned = set(code)
        for _ in range(6):  # unnamed helpers call further functions, which need names as well
            more = [t for t in called if t not in scanned and t not in functions and not self.runtime[0] <= t <= self.runtime[1] and p.bin.at(t)]
            if not more: break
            before = dict(called)
            scanned.update(more)
            extra, stop = self.calls(more)
            for t, k in extra.items(): before[t] = before.get(t, 0) + k
            self.call_counts = called = before
            stops |= {t for t in stop if t not in before or t in extra}
            known = dict(named)
            named = {**self.name_helpers(stops, code), **known}
        votes = {a: n for a, n in self.metadata_init(code).items() if a not in named} if not p.old else {}
        for a, n in votes.items():
            if n > 0.8 * called[a] and n >= 5: named[a] = ('init_metadata', 'void*', ['void* global'])
        for a in [a for a in votes if a in named]:  # the same without the memory barrier behind it
            head = re.match(rb'\x48\x83\xEC\x28\xE8(....)\xF0\x83\x0C\x24\x00', p.bin.data[p.bin.at(a):p.bin.at(a) + 14], re.S)
            inner = head and a + 9 + int.from_bytes(head[1], 'little', signed=True)
            for t in called:
                if head and t not in named and self.follow(t)[-1] == inner: named[t] = ('init_metadata', 'void*', ['void* global'])
        with open(os.path.join(folder, 'layout.tsv'), 'w', newline='\n') as f:
            for k, v in p.layout.items(): f.write('%s\t%X\n' % (k, v))
        with open(os.path.join(folder, 'noreturn.tsv'), 'w', newline='\n') as f:
            for a in sorted(stops): f.write('%X\n' % a)
        copies = self.twins(functions, named)
        for t, a in copies.items(): functions[t] = functions[a]
        self.copies = copies
        left = {t for t in called if t not in functions and t not in named and p.bin.at(t) and not self.runtime[0] <= t <= self.runtime[1] or t in ()}
        low = {t for t in called if t not in functions and t not in named and p.bin.at(t) and t < self.runtime[0] + 0x8000}
        left |= low
        for t, specs in self.by_method_argument(left, scanned).items():
            functions[t] = list(dict.fromkeys(specs)); copies[t] = t; left.discard(t)
        shells = {t for t, v in named.items() if v[0] == 'interface_invoke'}  # small generic library methods look like interface calls too
        for t, specs in self.by_method_argument(shells, scanned).items():
            functions[t] = list(dict.fromkeys(specs)); copies[t] = t; del named[t]
        self.guessed = {**self.lookalikes(left, functions), **self.related(left, functions)}
        for t, (score, a) in self.guessed.items(): functions[t] = functions[a]; copies[t] = a
        known = {v[0]: t for t, v in named.items()}
        for t in sorted(left - set(functions)):  # Math.Round pasted into a helper of its own
            refs = {self.follow(known[k])[-1] for k in ('math_modf', 'math_Math_Ceiling', 'math_Math_Floor') if k in known}
            f = self.features(t)
            if len(refs) == 3 and all(('call', r) in f for r in refs) and (p.bin.functions.get(t - p.bin.base) or 0) < 0x180: named[t] = ('math_RoundToInt', 'int', ['float x'])
        with open(os.path.join(folder, 'extra.tsv'), 'w', newline='\n') as f:  # unnamed code outside the runtime: kept as plain functions
            for t in sorted(called):
                if t not in functions and t not in named and t not in copies and p.bin.at(t):
                    f.write('%X\t%s_%X\n' % (t, 'runtime' if self.runtime[0] <= t <= self.runtime[1] else 'sub', t))
        with open(os.path.join(folder, 'helpers.tsv'), 'w', newline='\n') as f:
            taken_names = {}
            for a, (name, ret, args) in sorted(named.items(), key=lambda x: -called[x[0]]):
                taken_names[name] = n = taken_names.get(name, 0) + 1
                f.write('%X\t%s\t%s\t%s\n' % (a, name + ('__%d' % n if n > 1 else ''), ret, '\t'.join(args)))
        reached, apart = set(), {}
        variants = open(os.path.join(folder, 'variants.tsv'), 'w', encoding='utf-8', newline='\n')  # every method behind a folded address, with its own types
        with open(os.path.join(folder, 'functions.tsv'), 'w', encoding='utf-8', newline='\n') as f, variants:
            for a, items in functions.items():
                items.sort(key=lambda x: (p.type_image[m.methods[x[0]].declaring] not in chosen, self.sharing(x)))
                want = int(inside(items) and a not in copies)
                if not want and a not in called: continue
                index, cls, own = items[0]
                name = base = self.method_label(index, cls, own)
                ret, args, same = self.merged(items)
                if a and not same and len(args) > 4 and (p.bin.data[p.bin.at(a)] == 0xC3 or p.bin.data[p.bin.at(a):p.bin.at(a) + 3] == b'\xC2\0\0'): args = [('void*', 'a%d' % i) for i in range(4)]  # arguments on the stack would hide the locals of every caller
                if a in self.boxed: args = self.box(args, items)
                if not same: name = base = 'shared_%X' % a
                n = 2
                while name in taken: name, n = '%s__%d' % (base, n), n + 1
                taken[name] = a
                f.write('%X\t%d\t%s\t%s\t%s\n' % (a, want, name, ret, '\t'.join('%s %s' % x for x in args)))
                if want and not same:
                    for x in items:
                        if p.type_image[m.methods[x[0]].declaring] not in chosen or any(c != ('prim', 28) for c in x[1] + x[2]): continue
                        ret, args = self.prototype(*x)
                        if a in self.boxed: args = self.box(args, [x])
                        variants.write('%X\t%d\t%s\t%s\t%s\n' % (a, x[0], self.method_label(x[0]), ret, '\t'.join('%s %s' % y for y in args)))
                symbols[name] = [[x[0], [self.tree(c) for c in x[1]], [self.tree(c) for c in x[2]]] for x in items]
                if want:
                    if same: reached.add(min(items, key=self.sharing)[0])
                    for x in items:
                        if p.type_image[m.methods[x[0]].declaring] not in chosen: continue
                        if not same and self.sharing(x) == 0: reached.add(x[0])
                        elif self.sharing(x) == 1 and not same: apart.setdefault(x[0], []).append((a, x))
            for index, rows in sorted(apart.items()):  # generic methods that only exist for certain structs, behind folded addresses
                if index in reached: continue
                a, x = min(rows, key=lambda r: self.preference(r[1]))
                ret, args = self.prototype(*x)
                variants.write('%X\t%d\t%s\t%s\t%s\n' % (a, index, self.method_label(*x), ret, '\t'.join('%s %s' % y for y in args)))
        data = {}
        with open(os.path.join(folder, 'globals.tsv'), 'w', encoding='utf-8', newline='\n') as f:
            seen = {}
            for a, kind, index in p.usages():
                try:
                    if kind in ('type', 'typeref'):
                        b = self.bind(p.type(index), (), ())
                        name = self.label(b) + ('_TypeInfo' if kind == 'type' else '_Type')
                        ctype = (self.struct(b) + '_c*') if kind == 'type' and b[0] == 'def' else 'Il2CppClass*' if kind == 'type' else 'Il2CppType*'
                        value = self.tree(b)
                    elif kind == 'method': name, ctype, value = self.method_label(index) + '_Method', 'MethodInfo*', [index, [], []]
                    elif kind == 'methodspec':
                        i, c, o = p.spec(index)
                        c, o = [self.bind(t, (), ()) for t in c], [self.bind(t, (), ()) for t in o]
                        name, ctype, value = self.method_label(i, c, o) + '_Method', 'MethodInfo*', [i, [self.tree(t) for t in c], [self.tree(t) for t in o]]
                    elif kind == 'literal': name, ctype, value = 'StringLiteral_%d' % index, 'System_String*', m.literal(index)
                    else:
                        row = m.fieldRefs[index]
                        b = self.bind(p.type(row.type), (), ())
                        fi = m.types[b[1]].fieldStart + row.field
                        name, ctype, value = self.label(b) + '_' + re.sub(r'\W', '_', m.string(m.fields[fi].name)) + '_Field', 'void*', fi
                except (IndexError, TypeError, KeyError): continue  # a number that only looks like a reference
                base, n = name, 2
                while name in seen or name in taken: name, n = '%s__%d' % (base, n), n + 1
                seen[name] = 1
                data[name] = [kind, value]
                f.write('%X\t%s\t%s\n' % (a, name, ctype))
        with open(os.path.join(folder, 'interfaces.tsv'), 'w', encoding='utf-8', newline='\n') as f:  # how the methods of each interface are called, by slot
            for name, (kind, value) in data.items():
                if kind != 'type' or value[0] != 'def' or not m.types[value[1]].flags & 0x20: continue
                t, r = m.types[value[1]], untree(value)
                rows = {m.methods[i].slot: self.shape(i, r[2]) for i in range(t.methodStart, t.methodStart + t.methodCount)} if t.methodCount else {}
                if rows: f.write('%s\t%s\n' % (name, '\t'.join(rows.get(s, '') for s in range(max(rows) + 1))))
        with open(os.path.join(folder, 'methods.tsv'), 'w', encoding='utf-8', newline='\n') as f:  # shared code is told which method it stands for: the exact signature by the name of that global
            for name, (kind, value) in data.items():
                if kind not in ('method', 'methodspec'): continue
                index, cls, own = value[0], tuple(map(untree, value[1])), tuple(map(untree, value[2]))
                x = m.methods[index]
                if len(cls) < len(p.generic_names(m.types[x.declaring].container)) or len(own) < len(p.generic_names(x.container)): continue
                ret, args = self.prototype(index, cls, own)
                f.write('%s\t%s\t%s\n' % (name, ret, '\t'.join(t for t, _ in args)))
        with open(os.path.join(folder, 'catches.tsv'), 'w', encoding='utf-8', newline='\n') as f:  # catch blocks: they continue inside the function
            usage = {a: (k, i) for a, k, i in p.usages()}
            code = {a: items for a, items in functions.items() if inside(items) and a not in copies}
            self.handlers = {a: x for a, x in tables(p.bin).items() if a in code}
            for a, x in sorted(self.handlers.items()):
                for low, high, top, rows in x['try']:
                    for handler, to in rows:
                        o = p.bin.at(handler)
                        text, names_ = p.bin.data[o:o + (p.bin.functions.get(handler - p.bin.base) or 0x80)], []
                        for k in range(len(text) - 7):
                            if text[k] & 0xF8 == 0x48 and text[k + 1] in (0x8B, 0x8D) and text[k + 2] & 0xC7 == 5:
                                u = usage.get(handler + k + 7 + struct.unpack_from('<i', text, k + 3)[0])
                                if u and u[0] == 'type': names_.append(p.name(p.type(u[1])))
                                elif self.builtin_().get(handler + k + 7 + struct.unpack_from('<i', text, k + 3)[0]) == ('prim', 28): names_.append('System.Object')  # catch { … }
                        if not names_ and b'\xE8' not in text[:text.find(b'\xC3') + 1]: names_.append('finally')  # keeps the exception for the end of the finally block
                        ranges = x['ranges']
                        final = a + (p.bin.functions.get(a - p.bin.base) or 0)
                        inner = [(s, ranges[i + 1][0] if i + 1 < len(ranges) else final) for i, (s, state) in enumerate(ranges) if low <= state <= high]
                        if to:  # what comes after the try block may count as part of it when nothing there can fail
                            q = p.bin.at(to[0])
                            edge = to[0] - 2 if p.bin.data[q - 2] == 0xEB else to[0] - 5 if p.bin.data[q - 5] == 0xE9 else to[0]
                            inner = [(s, edge if s < to[0] < e else e) for s, e in inner]
                        if not inner and names_ == ['finally']: names_ = []  # nothing in it can fail
                        f.write('%X\t%X\t%s\t%s\t%d-%d\t%s\t%d,%d\n' % ((a, handler, ','.join('%X' % t for t in to), ';'.join(names_), low, high, ' '.join('%X-%X' % r for r in inner)) + self.caught(handler)))
        with open(os.path.join(folder, 'types.tsv'), 'w', encoding='utf-8', newline='\n') as f:
            vt, names = p.layout['vtable'], {}
            for name, (size, ctype) in self.boxes.items(): f.write('S\t%s\t%d\t0\t16 %s value\nT\t%s\t0\t\nV\t%s\t%d\t\n' % (name, size + 16, ctype, name, name, vt))
            while self.queue:
                r = self.queue.pop()
                name = self.names[r]; names[name] = self.tree(r)
                if r[0] in ('array', 'marray'):
                    size, _ = self.size_align(r[1])
                    f.write('A\t%s\t%s\t%d\n' % (name, self.ctype(r[1]), size)); continue
                if r[0] != 'def': continue
                t = m.types[r[1]]
                if t.bits & 2:
                    size, _, rows = self.layout(r)
                    values = {}
                    for k in range(t.fieldStart, t.fieldStart + t.fieldCount):
                        if k in p.field_default: values.setdefault(re.sub(r'\W', '_', m.string(m.fields[k].name)), p.constant(p.field_default[k]))
                    f.write('E\t%s\t%d\t%s\n' % (name, size, '\t'.join('%s=%d' % (k, int(v)) for k, v in values.items())))
                    continue
                size, _, rows = self.layout(r)
                invoke = None
                if any(x[1] == 'invoke_impl' for x in rows):
                    invoke = next((self.shape(i, r[2]) for i in range(t.methodStart, t.methodStart + t.methodCount) if m.string(m.methods[i].name) == 'Invoke'), None) if t.methodCount else None
                f.write('S\t%s\t%d\t%d\t%s\n' % (name, size, t.bits & 1, '\t'.join('%d %s %s' % (o, 'fn:' + invoke if n == 'invoke_impl' and invoke else self.ctype(b), n) for (o, _, b, _), n in zip(rows, once(x[1] for x in rows)))))
                size, rows = self.statics(r)
                f.write('T\t%s\t%d\t%s\n' % (name, size, '\t'.join('%d %s %s' % (o, self.ctype(b), n) for (o, _, b), n in zip(rows, once(x[1] for x in rows)))))
                f.write('V\t%s\t%d\t%s\n' % (name, vt, '\t'.join('_%d_%s' % (s, re.sub(r'\W', '_', m.string(m.methods[i].name)) + '|' + self.shape(i, r[2] if m.methods[i].declaring == r[1] else ()) if i >= 0 else 'unknown') for s, i in enumerate(self.vtable(r)))))
        with open(os.path.join(folder, 'tails.tsv'), 'w', newline='\n') as f:  # jumps that are really calls at the end of a function
            starts = set(taken.values()) | set(named) | {t for t in called if t not in functions and p.bin.at(t)}
            for a, t in sorted(self.tails.items()):
                if t in starts: f.write('%X\t%X\n' % (a, t))
        with open(os.path.join(folder, 'maps.json'), 'w', encoding='utf-8') as f:
            json.dump({'functions': symbols, 'globals': data, 'types': names}, f)
        return len(functions), sum(1 for a, items in functions.items() if any(p.type_image[m.methods[x[0]].declaring] in chosen for x in items)), len(names), len(data)

    def tree(self, r):
        return [r[0], r[1], [self.tree(a) for a in r[2]]] if r[0] == 'def' else [r[0], r[1]] if r[0] == 'prim' else [r[0], self.tree(r[1])]
