"""Minimal 64-bit PE reader: address mapping, function table and pointer lookups."""
import struct


class PE:
    def __init__(self, path):
        with open(path, 'rb') as f:
            self.data = d = f.read()
        if d[:2] != b'MZ':
            raise ValueError('not a PE file: %s' % path)
        pe = struct.unpack_from('<I', d, 0x3C)[0]
        machine, count = struct.unpack_from('<HH', d, pe + 4)
        if machine != 0x8664:
            raise ValueError('only x86-64 is supported, machine=%#x' % machine)
        opt = pe + 24
        self.base = struct.unpack_from('<Q', d, opt + 24)[0]
        first = opt + struct.unpack_from('<H', d, pe + 20)[0]
        self.sections = []
        for i in range(count):
            name, vsize, va, rsize, raw = struct.unpack_from('<8sIIII', d, first + 40 * i)
            flags = struct.unpack_from('<I', d, first + 40 * i + 36)[0]
            self.sections.append((name.rstrip(b'\0').decode(), va, max(vsize, rsize), raw, rsize, flags))
        rva, size = struct.unpack_from('<II', d, opt + 112 + 8 * 3)
        self.functions, self.pieces, parents = {}, {}, {}
        at = self.offset(rva)
        for i in range(size // 12):
            begin, end, unwind = struct.unpack_from('<III', d, at + 12 * i)
            if begin:
                self.functions[begin] = end - begin
                o = self.offset(unwind)
                if o is not None and d[o] >> 3 & 4:  # chained: this piece belongs to another function
                    parents[begin] = struct.unpack_from('<I', d, o + 4 + 2 * (d[o + 2] + 1 & ~1))[0]
        self.function_starts = sorted(b for b in self.functions if b not in parents)
        for begin in parents:
            root, n = begin, 0
            while root in parents and n < 64: root, n = parents[root], n + 1
            self.pieces.setdefault(root, []).append(begin)

    def exports(self):
        """{name: address}"""
        d = self.data
        table = self.offset(struct.unpack_from('<I', d, struct.unpack_from('<I', d, 0x3C)[0] + 24 + 112)[0])
        if table is None: return {}
        _, names, functions, name_list, ordinals = struct.unpack_from('<5I', d, table + 20)
        out = {}
        for i in range(names):
            s = self.offset(struct.unpack_from('<I', d, self.offset(name_list) + 4 * i)[0])
            index = struct.unpack_from('<H', d, self.offset(ordinals) + 2 * i)[0]
            out[d[s:d.index(b'\0', s)].decode()] = self.base + struct.unpack_from('<I', d, self.offset(functions) + 4 * index)[0]
        return out

    def offset(self, rva):
        for _, va, vsize, raw, rsize, _ in self.sections:
            if va <= rva < va + vsize:
                return raw + rva - va if rva - va < rsize else None
        return None

    def rva(self, offset):
        for _, va, _, raw, rsize, _ in self.sections:
            if raw <= offset < raw + rsize:
                return va + offset - raw
        return None

    def at(self, address):
        """File offset of a virtual address, or None."""
        return self.offset(address - self.base) if address >= self.base else None

    def u64(self, address, index=0):
        return struct.unpack_from('<Q', self.data, self.at(address) + 8 * index)[0]

    def array(self, address, count):
        return struct.unpack_from('<%dQ' % count, self.data, self.at(address)) if count else ()

    def find(self, needle, align=8):
        """Virtual addresses of every aligned occurrence outside executable sections."""
        for _, va, _, raw, rsize, flags in self.sections:
            if flags & 0x20000000:
                continue
            i = self.data.find(needle, raw, raw + rsize)
            while i >= 0:
                if (i - raw) % align == 0:
                    yield self.base + va + i - raw
                i = self.data.find(needle, i + 1, raw + rsize)

    def find_pointer(self, address):
        return self.find(struct.pack('<Q', address))
