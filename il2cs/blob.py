"""Reader for constant values and custom attributes stored in the metadata."""
import struct

PRIMITIVE = {0x02: '<?', 0x03: '<H', 0x04: '<b', 0x05: '<B', 0x06: '<h', 0x07: '<H', 0x0A: '<q', 0x0B: '<Q', 0x0C: '<f', 0x0D: '<d'}


class TypeRef:
    def __init__(self, index): self.index = index


class EnumValue:
    def __init__(self, type_index, value): self.type, self.value = type_index, value


class Blob:
    def __init__(self, program, position):
        self.program, self.data, self.pos, self.packed = program, program.meta.data, position, program.meta.version >= 29

    def byte(self):
        self.pos += 1
        return self.data[self.pos - 1]

    def raw(self, fmt):
        value = struct.unpack_from(fmt, self.data, self.pos)[0]
        self.pos += struct.calcsize(fmt)
        return value

    def uint(self):
        if not self.packed: return self.raw('<I')
        b = self.byte()
        if b & 0x80 == 0: return b
        if b & 0xC0 == 0x80: return (b & 0x3F) << 8 | self.byte()
        if b & 0xE0 == 0xC0: return (b & 0x1F) << 24 | self.byte() << 16 | self.byte() << 8 | self.byte()
        if b == 0xF0: return self.raw('<I')
        if b == 0xFE: return 0xFFFFFFFE
        if b == 0xFF: return 0xFFFFFFFF
        raise ValueError('bad compressed integer %#x' % b)

    def int(self):
        if not self.packed: return self.raw('<i')
        v = self.uint()
        if v == 0xFFFFFFFF: return -2147483648
        return -(v >> 1) - 1 if v & 1 else v >> 1

    def tag(self):
        kind = self.byte()
        if kind == 0x55:
            index = self.int()
            return self.program.enum_base(index), index
        return kind, None

    def value(self, kind, enum=None):
        if kind == 0x08: v = self.int()
        elif kind == 0x09: v = self.uint()
        elif kind in PRIMITIVE: v = self.raw(PRIMITIVE[kind])
        elif kind == 0x0E:
            n = self.int()
            if n < 0: return None
            self.pos += n
            return self.data[self.pos - n:self.pos].decode('utf-8', 'replace')
        elif kind == 0x1D:
            n = self.int()
            if n < 0: return None
            item, item_enum = self.tag()
            mixed = self.byte()
            return [self.value(*(self.tag() if mixed else (item, item_enum))) for _ in range(n)]
        elif kind == 0xFF: return TypeRef(self.int())
        elif kind == 0x1C: return None
        else: raise ValueError('constant of type %#x' % kind)
        return v if enum is None else EnumValue(enum, v)

    def attributes(self):
        """[(constructor method index, args, [(name, value)])]"""
        meta = self.program.meta
        ctors = [None] * self.uint()
        ctors = [self.raw('<i') for _ in ctors]
        out = []
        for ctor in ctors:
            argc, fields, props = self.uint(), self.uint(), self.uint()
            args = [self.value(*self.tag()) for _ in range(argc)]
            named = []
            for kind, count in (('f', fields), ('p', props)):
                for _ in range(count):
                    v = self.value(*self.tag())
                    member, owner = self.int(), meta.methods[ctor].declaring
                    if member < 0:
                        owner, member = self.uint(), -(member + 1)
                    t = meta.types[owner]
                    row = meta.fields[t.fieldStart + member] if kind == 'f' else meta.properties[t.propertyStart + member]
                    named.append((meta.string(row.name), v))
            out.append((ctor, args, named))
        return out
