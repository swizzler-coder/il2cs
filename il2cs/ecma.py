"""Reads compiled .NET assemblies: types, methods and their instructions."""
import re
import struct

T = {0x00: '2SGGG', 0x01: 'rSS', 0x02: '4SStfm', 0x04: '2SB', 0x06: '422SBp', 0x08: '22S', 0x09: 'Tt', 0x0A: 'eSB', 0x0B: '2cB', 0x0C: 'auB', 0x0D: 'hB', 0x0E: '2dB', 0x0F: '24T', 0x10: '4f',
     0x11: 'B', 0x12: 'Tv', 0x14: '2St', 0x15: 'Tq', 0x17: '2SB', 0x18: '2ms', 0x19: 'Tkk', 0x1A: 'S', 0x1B: 'B', 0x1C: '2wSM', 0x1D: '4f', 0x20: '422224BSS', 0x21: '4', 0x22: '444',
     0x23: '22224BSSB', 0x24: '4x', 0x25: '444x', 0x26: '4SB', 0x27: '44SSi', 0x28: '44Si', 0x29: 'TT', 0x2A: '22oS', 0x2B: 'kB', 0x2C: 'gt'}
PLAIN = {'T': 2, 'f': 4, 'm': 6, 'p': 8, 'v': 0x14, 'q': 0x17, 'M': 0x1A, 'g': 0x2A, 'x': 0x23}
CODED = {'t': (2, (2, 1, 0x1B)), 'c': (2, (4, 8, 0x17)), 'a': (5, (6, 4, 1, 2, 8, 9, 10, 0, 14, 0x17, 0x14, 0x11, 0x1A, 0x1B, 0x20, 0x23, 0x26, 0x27, 0x28, 0x2A, 0x2C, 0x2B)), 'h': (1, (4, 8)),
         'd': (2, (2, 6, 0x20)), 'e': (3, (2, 1, 0x1A, 6, 0x1B)), 's': (1, (0x14, 0x17)), 'k': (1, (6, 10)), 'w': (1, (4, 6)), 'i': (2, (0x26, 0x23, 0x27)), 'u': (3, (0, 0, 6, 10, 0)),
         'r': (2, (0, 0x1A, 0x23, 1)), 'o': (1, (2, 6))}
SIMPLE = """nop break ldarg.0 ldarg.1 ldarg.2 ldarg.3 ldloc.0 ldloc.1 ldloc.2 ldloc.3 stloc.0 stloc.1 stloc.2 stloc.3 ldarg.s ldarga.s starg.s ldloc.s ldloca.s stloc.s ldnull ldc.i4.m1 ldc.i4.0 ldc.i4.1
ldc.i4.2 ldc.i4.3 ldc.i4.4 ldc.i4.5 ldc.i4.6 ldc.i4.7 ldc.i4.8 ldc.i4.s ldc.i4 ldc.i8 ldc.r4 ldc.r8 - dup pop jmp call calli ret br.s brfalse.s brtrue.s beq.s bge.s bgt.s ble.s blt.s bne.un.s bge.un.s
bgt.un.s ble.un.s blt.un.s br brfalse brtrue beq bge bgt ble blt bne.un bge.un bgt.un ble.un blt.un switch ldind.i1 ldind.u1 ldind.i2 ldind.u2 ldind.i4 ldind.u4 ldind.i8 ldind.i ldind.r4 ldind.r8
ldind.ref stind.ref stind.i1 stind.i2 stind.i4 stind.i8 stind.r4 stind.r8 add sub mul div div.un rem rem.un and or xor shl shr shr.un neg not conv.i1 conv.i2 conv.i4 conv.i8 conv.r4 conv.r8 conv.u4 conv.u8
callvirt cpobj ldobj ldstr newobj castclass isinst conv.r.un - - unbox throw ldfld ldflda stfld ldsfld ldsflda stsfld stobj conv.ovf.i1.un conv.ovf.i2.un conv.ovf.i4.un conv.ovf.i8.un conv.ovf.u1.un
conv.ovf.u2.un conv.ovf.u4.un conv.ovf.u8.un conv.ovf.i.un conv.ovf.u.un box newarr ldlen ldelema ldelem.i1 ldelem.u1 ldelem.i2 ldelem.u2 ldelem.i4 ldelem.u4 ldelem.i8 ldelem.i ldelem.r4 ldelem.r8 ldelem.ref
stelem.i stelem.i1 stelem.i2 stelem.i4 stelem.i8 stelem.r4 stelem.r8 stelem.ref ldelem stelem unbox.any - - - - - - - - - - - - - conv.ovf.i1 conv.ovf.u1 conv.ovf.i2 conv.ovf.u2 conv.ovf.i4 conv.ovf.u4
conv.ovf.i8 conv.ovf.u8 - - - - - - - refanyval ckfinite - - mkrefany - - - - - - - - - ldtoken conv.u2 conv.u1 conv.i conv.ovf.i conv.ovf.u add.ovf add.ovf.un mul.ovf mul.ovf.un sub.ovf sub.ovf.un endfinally
leave leave.s stind.i conv.u""".split()
LONG = """arglist ceq cgt cgt.un clt clt.un ldftn ldvirtftn - ldarg ldarga starg ldloc ldloca stloc localloc - endfilter unaligned. volatile. tail. initobj constrained. cpblk initblk no. rethrow - sizeof refanytype
readonly.""".split()
TOKEN = {'jmp', 'call', 'calli', 'callvirt', 'cpobj', 'ldobj', 'ldstr', 'newobj', 'castclass', 'isinst', 'unbox', 'ldfld', 'ldflda', 'stfld', 'ldsfld', 'ldsflda', 'stsfld', 'stobj', 'box', 'newarr', 'ldelema', 'ldelem',
         'stelem', 'unbox.any', 'refanyval', 'mkrefany', 'ldtoken', 'ldftn', 'ldvirtftn', 'initobj', 'constrained.', 'sizeof'}
BRANCH = {'br', 'brfalse', 'brtrue', 'beq', 'bge', 'bgt', 'ble', 'blt', 'bne.un', 'bge.un', 'bgt.un', 'ble.un', 'blt.un', 'leave'}


class Assembly:
    def __init__(self, path):
        with open(path, 'rb') as f: self.data = d = f.read()
        u4 = lambda a: struct.unpack_from('<I', d, a)[0]
        u2 = lambda a: struct.unpack_from('<H', d, a)[0]
        pe = u4(0x3C)
        optional = pe + 24
        plus = u2(optional) == 0x20B
        at = optional + u2(pe + 20)
        self.sections = [struct.unpack_from('<IIII', d, at + 40 * i + 8) for i in range(u2(pe + 6))]  # size, address, raw size, raw position
        header = self.at(u4(optional + (112 if plus else 96) + 14 * 8))
        root = self.at(u4(header + 8))
        o = root + 16 + u4(root + 12)
        self.streams = {}
        for _ in range(u2(o + 2 - 0) if False else struct.unpack_from('<H', d, o + 2)[0]):
            where, size = u4(o + 4), u4(o + 8)
            end = d.index(b'\0', o + 12)
            self.streams[d[o + 12:end].decode()] = (root + where, size)
            o += 8 + (end - (o + 12) + 4 & ~3)
        t = self.streams['#~'][0]
        sizes, valid = d[t + 6], struct.unpack_from('<Q', d, t + 8)[0]
        o, self.rows = t + 24, {}
        for k in range(64):
            if valid >> k & 1: self.rows[k] = u4(o); o += 4
        width = {'2': 2, '4': 4, 'S': 4 if sizes & 1 else 2, 'G': 4 if sizes & 2 else 2, 'B': 4 if sizes & 4 else 2}
        for c, k in PLAIN.items(): width[c] = 4 if self.rows.get(k, 0) >= 0x10000 else 2
        for c, (bits, ks) in CODED.items(): width[c] = 4 if max(self.rows.get(k, 0) for k in ks) >= 1 << 16 - bits else 2
        self.tables = {}
        for k in sorted(self.rows):
            n = self.rows[k]
            one = struct.Struct('<' + ''.join('I' if width[c] == 4 else 'H' for c in T[k]))
            self.tables[k] = [one.unpack_from(d, o + i * one.size) for i in range(n)]
            o += one.size * n
        self._text = {}
        self.outer = {a: b for a, b in self.tables.get(0x29, ())}

    def at(self, rva): return next((rva - a + raw for size, a, _, raw in self.sections if a <= rva < a + max(size, 1)), None)

    def string(self, i):
        if i not in self._text:
            o = self.streams['#Strings'][0] + i
            self._text[i] = self.data[o:self.data.index(b'\0', o)].decode('utf-8', 'surrogatepass')
        return self._text[i]

    def compressed(self, o):
        b = self.data[o]
        if b < 0x80: return b, o + 1
        if b < 0xC0: return (b & 0x3F) << 8 | self.data[o + 1], o + 2
        return (b & 0x1F) << 24 | self.data[o + 1] << 16 | self.data[o + 2] << 8 | self.data[o + 3], o + 4

    def blob(self, i):
        n, o = self.compressed(self.streams['#Blob'][0] + i)
        return self.data[o:o + n]

    def user(self, i):
        n, o = self.compressed(self.streams['#US'][0] + i)
        return self.data[o:o + n - 1].decode('utf-16-le', 'surrogatepass') if n else ''

    def decoded(self, kind, value):
        """(table, row counted from 0) of a coded index."""
        bits, ks = CODED[kind]
        return ks[value & (1 << bits) - 1], (value >> bits) - 1

    # ---- types: ('name', namespace, (names…)) or the shapes of world.py, with ('!', n) and ('!!', n) for type parameters --------
    def type_name(self, table, row):
        names, ns = [], ''
        while True:
            if table == 2:
                _, name, space, _, _, _ = self.tables[2][row]
                names.append(self.string(name))
                if row + 1 not in self.outer: ns = self.string(space); break
                row = self.outer[row + 1] - 1
            else:
                scope, name, space = self.tables[1][row]
                names.append(self.string(name))
                k, r = self.decoded('r', scope)
                if k != 1: ns = self.string(space); break
                row = r
        return 'name', ns, tuple(reversed(names))

    def type(self, table, row):
        if table == 0x1B: return self.signature_type(self.blob(self.tables[0x1B][row][0]), 0)[0]
        return self.type_name(table, row)

    def signature_type(self, b, o):
        k, o = b[o], o + 1
        num = lambda o: (b[o], o + 1) if b[o] < 0x80 else ((b[o] & 0x3F) << 8 | b[o + 1], o + 2) if b[o] < 0xC0 else ((b[o] & 0x1F) << 24 | b[o + 1] << 16 | b[o + 2] << 8 | b[o + 3], o + 4)
        if k <= 0x0E or k in (0x16, 0x18, 0x19, 0x1C): return ('prim', k), o
        if k == 0x0F: t, o = self.signature_type(b, o); return ('ptr', t), o
        if k == 0x10: t, o = self.signature_type(b, o); return ('byref', t), o
        if k in (0x11, 0x12):
            v, o = num(o)
            return self.type(*self.decoded('t', v)), o
        if k == 0x13: v, o = num(o); return ('!', v), o
        if k == 0x1E: v, o = num(o); return ('!!', v), o
        if k == 0x15:
            t, o = self.signature_type(b, o)
            n, o = num(o)
            args = []
            for _ in range(n): a, o = self.signature_type(b, o); args.append(a)
            return ('inst', t, tuple(args)), o
        if k == 0x1D: t, o = self.signature_type(b, o); return ('array', t), o
        if k == 0x14:
            t, o = self.signature_type(b, o)
            _, o = num(o)
            for _ in range(2):
                n, o = num(o)
                for _ in range(n): _, o = num(o)
            return ('marray', t), o
        if k in (0x1F, 0x20): _, o = num(o); return self.signature_type(b, o)
        if k == 0x45: return self.signature_type(b, o)
        if k == 0x1B:
            _, _, _, o = self.method_signature(b, o)
            return ('prim', 0x18), o
        raise ValueError('type 0x%X' % k)

    def method_signature(self, b, o=0):
        """(has this, number of type parameters, [return type, parameters…], end)"""
        flags, o = b[o], o + 1
        num = lambda o: (b[o], o + 1) if b[o] < 0x80 else ((b[o] & 0x3F) << 8 | b[o + 1], o + 2)
        generic = 0
        if flags & 0x10: generic, o = num(o)
        n, o = num(o)
        rows = []
        for _ in range(n + 1): t, o = self.signature_type(b, o); rows.append(t)
        return bool(flags & 0x20), generic, rows, o

    def list(self, blob):
        """Types of local variables or of a generic method's arguments."""
        n, o = blob[1], 2
        if n >= 0x80: n, o = (n & 0x3F) << 8 | blob[2], 3
        out = []
        for _ in range(n): t, o = self.signature_type(blob, o); out.append(t)
        return out

    def method(self, token):
        """(type, name, has this, type parameters, [return type, parameters…], arguments for the type parameters) of a method that an instruction names."""
        table, row, own = token >> 24, (token & 0xFFFFFF) - 1, ()
        if table == 0x2B:
            m, inst = self.tables[0x2B][row]
            table, row = self.decoded('k', m)
            own = tuple(self.list(self.blob(inst)))
        if table == 6:
            r = self.tables[6][row]
            return self.type_name(2, self.owner(6, row)), self.string(r[3]), *self.method_signature(self.blob(r[4]))[:3], own
        parent, name, sig = self.tables[10][row]
        k, r = self.decoded('e', parent)
        if k == 6: return self.type_name(2, self.owner(6, r)), self.string(name), *self.method_signature(self.blob(sig))[:3], own
        return self.type(k, r), self.string(name), *self.method_signature(self.blob(sig))[:3], own

    def field(self, token):
        """(type, name, type of the field)"""
        table, row = token >> 24, (token & 0xFFFFFF) - 1
        if table == 4: return self.type_name(2, self.owner(4, row)), self.string(self.tables[4][row][1]), self.signature_type(self.blob(self.tables[4][row][2]), 1)[0]
        parent, name, sig = self.tables[10][row]
        return self.type(*self.decoded('e', parent)), self.string(name), self.signature_type(self.blob(sig), 1)[0]

    def owner(self, table, row):
        """The type definition a field or method belongs to."""
        import bisect
        column = 4 if table == 4 else 5
        if not hasattr(self, '_starts'): self._starts = {}
        if table not in self._starts: self._starts[table] = [r[column] - 1 for r in self.tables[2]]
        return bisect.bisect_right(self._starts[table], row) - 1

    def methods(self, row):
        """Rows of the methods of a type definition."""
        t = self.tables[2]
        return range(t[row][5] - 1, t[row + 1][5] - 1 if row + 1 < len(t) else len(self.tables[6]))

    def initial(self, field_row):
        """The bytes a field starts with."""
        rva = next((r[0] for r in self.tables.get(0x1D, ()) if r[1] == field_row + 1), None)
        return None if rva is None else self.at(rva)

    def body(self, row):
        """(local types, {position: (instruction, operand, next position)}, exception clauses [kind, try from, try to, handler from, handler to, type token])"""
        rva = self.tables[6][row][0]
        if not rva: return None
        d, o = self.data, self.at(rva)
        clauses, local = [], ()
        if d[o] & 3 == 2: size, start = d[o] >> 2, o + 1
        else:
            flags, _, size, sig = struct.unpack_from('<HHII', d, o)
            start = o + 12
            if sig: local = self.list(self.blob(self.tables[0x11][(sig & 0xFFFFFF) - 1][0]))
            q = start + size
            while flags & 8:
                q = q + 3 & ~3
                fat = d[q] & 0x40
                n = struct.unpack_from('<I', d, q)[0] >> 8 if fat else d[q + 1]
                for i in range((n - 4) // (24 if fat else 12)):
                    k, a, b, c, e, t = struct.unpack_from('<IIIIII', d, q + 4 + 24 * i) if fat else struct.unpack_from('<HHBHBI', d, q + 4 + 12 * i)
                    clauses.append((k, a, a + b, c, c + e, t))
                if not d[q] & 0x80: break
                q += n
        code, i, out = d[start:start + size], 0, {}
        while i < size:
            at, c, arg = i, code[i], None
            i += 1
            if c == 0xFE: name = LONG[code[i]]; i += 1
            else: name = SIMPLE[c]
            short = name.endswith('.s')
            base = name[:-2] if short else name
            if base in TOKEN: arg = struct.unpack_from('<I', code, i)[0]; i += 4
            elif base in BRANCH:
                arg = struct.unpack_from('<b' if short else '<i', code, i)[0]
                i += 1 if short else 4
                arg += i
            elif base in ('ldarg', 'ldarga', 'starg', 'ldloc', 'ldloca', 'stloc'): arg = code[i] if short else struct.unpack_from('<H', code, i)[0]; i += 1 if short else 2
            elif re.fullmatch(r'(ldarg|ldloc|stloc)\.\d', name): base, arg = name[:-2], int(name[-1])
            elif name == 'ldc.i4.s': base, arg = 'ldc.i4', struct.unpack_from('<b', code, i)[0]; i += 1
            elif name == 'ldc.i4': arg = struct.unpack_from('<i', code, i)[0]; i += 4
            elif name.startswith('ldc.i4.'): base, arg = 'ldc.i4', -1 if name.endswith('m1') else int(name[-1])
            elif name == 'ldc.i8': arg = struct.unpack_from('<q', code, i)[0]; i += 8
            elif name == 'ldc.r4': arg = struct.unpack_from('<I', code, i)[0]; i += 4
            elif name == 'ldc.r8': arg = struct.unpack_from('<Q', code, i)[0]; i += 8
            elif name == 'switch':
                n = struct.unpack_from('<I', code, i)[0]
                i += 4 + 4 * n
                arg = [x + i for x in struct.unpack_from('<%di' % n, code, i - 4 * n)]
            elif name in ('unaligned.', 'no.'): i += 1
            out[at] = base, arg, i
        return local, out, clauses
