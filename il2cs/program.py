"""Joins the metadata with the compiled binary: type table, method addresses, field offsets, constants."""
import os
import re
import struct
from collections import namedtuple
from .blob import Blob
from .layout import detect
from .metadata import Metadata
from .pe import PE

RESERVED = set('abstract as base bool break byte case catch char checked class const continue decimal default delegate do double else enum event '
               'explicit extern false finally fixed float for foreach goto if implicit in int interface internal is lock long namespace new null '
               'object operator out override params private protected public readonly ref return sbyte sealed short sizeof stackalloc static '
               'string struct switch this throw true try typeof uint ulong unchecked unsafe ushort using virtual void volatile while'.split())
IL2CPP = {1: 'void', 2: 'bool', 3: 'char', 4: 'sbyte', 5: 'byte', 6: 'short', 7: 'ushort', 8: 'int', 9: 'uint', 10: 'long',
          11: 'ulong', 12: 'float', 13: 'double', 14: 'string', 22: 'TypedReference', 24: 'System.IntPtr', 25: 'System.UIntPtr', 28: 'object'}
PTR, VALUETYPE, CLASS, VAR, ARRAY, GENERICINST, FNPTR, SZARRAY, MVAR = 15, 17, 18, 19, 20, 21, 27, 29, 30
KEYWORDS = {'System.' + a: b for a, b in dict(
    Void='void', Boolean='bool', Char='char', SByte='sbyte', Byte='byte', Int16='short', UInt16='ushort', Int32='int',
    UInt32='uint', Int64='long', UInt64='ulong', Single='float', Double='double', String='string', Object='object',
    Decimal='decimal').items()}
USAGE = {1: 'type', 2: 'typeref', 3: 'method', 4: 'field', 5: 'literal', 6: 'methodspec', 7: 'fieldrva'}

Type = namedtuple('Type', 'kind data attrs byref')


class Program:
    def __init__(self, binary, metadata):
        self.meta, self.bin = Metadata(metadata), PE(binary)
        self._names, self._types, self._layout, self.moved = {}, {}, None, {}
        self.old = self.meta.version < 24.2  # everything in one big table, before each assembly got its own
        self.byref_bit = 0x40 if self.meta.version < 27.2 else 0x20
        self._find_metadata_registration()
        if self.old: self._find_code_registration()
        else: self._find_modules()
        self._index_constants()

    # ---- tables inside the binary -------------------------------------------------------------
    def _find_metadata_registration(self):
        n, b = len(self.meta.types), self.bin
        for at in b.find(struct.pack('<Q', n)):
            o = b.at(at)
            v = struct.unpack_from('<4Q', b.data, o)
            if v[2] == n and b.at(v[1]) and b.at(v[3]):
                r = struct.unpack_from('<16Q', b.data, o - 80)
                if all(b.at(r[i]) for i in (1, 3, 5, 7, 9)):
                    self.type_pointers = b.array(r[7], r[6])
                    self.generic_insts = b.array(r[3], r[2])
                    self.generic_table = (r[5], r[4])
                    self.method_specs = list(struct.iter_unpack('<3i', b.data[b.at(r[9]):b.at(r[9]) + 12 * r[8]]))
                    self.field_offset_tables = b.array(r[11], n)
                    self.type_sizes = b.array(r[13], n)
                    self.usage_table = b.array(r[15], r[14]) if self.meta.version < 27 else ()
                    return
        raise ValueError('metadata registration not found; the binary may be packed or protected')

    @property
    def layout(self):
        """Offsets inside the runtime's class object."""
        if self._layout is None: self._layout = detect(self.bin)
        return self._layout

    def _find_code_registration(self):
        """Up to Unity 2018 there is one list with the code of all methods."""
        b, self.modules = self.bin, {}
        count = max(m.methodIndex for m in self.meta.methods) + 1
        for at in b.find(struct.pack('<Q', count)):
            r = struct.unpack_from('<12Q', b.data, b.at(at))
            if all(b.at(r[i]) for i in (1, 5, 7)) and r[8] == len(self.meta.attributeInfo) and b.at(r[9]):
                self.method_pointers = b.array(r[1], r[0])
                self.generic_pointers = b.array(r[5], r[4])
                self.attribute_code = b.array(r[9], r[8])
                return
        raise ValueError('code registration not found; the binary may be packed or protected')

    def _find_modules(self):
        b, self.modules = self.bin, {}
        images = self.meta.images
        for image in images:
            name = self.meta.string(image.name)
            for s in b.find(b'\0' + name.encode() + b'\0', 1):
                for p in b.find_pointer(s + 1):
                    count, table = struct.unpack_from('<QQ', b.data, b.at(p) + 8)
                    if count <= len(self.meta.methods) and (count == 0 or b.at(table)):
                        self.modules[name] = (p, b.array(table, count))
                        break
                if name in self.modules:
                    break
        self.generic_pointers = ()
        first = self.modules[self.meta.string(images[0].name)][0]
        for slot in b.find_pointer(first):
            for back in range(len(images)):
                for p in b.find_pointer(slot - 8 * back):
                    if b.u64(p - 8) == len(images):
                        self.generic_pointers = b.array(b.u64(p - 8 * 13), b.u64(p - 8 * 14))
                        return

    def _index_constants(self):
        m = self.meta
        self.field_default = {d.field: d for d in m.fieldDefaults}
        self.param_default = {d.param: d for d in m.paramDefaults}
        self.type_image, self.attribute_range = {}, {}
        for index, image in enumerate(m.images):
            for t in range(image.typeStart, image.typeStart + image.typeCount):
                self.type_image[t] = index
            for a in range(image.attrStart, image.attrStart + image.attrCount):
                self.attribute_range[index, (m.attributeInfo if self.old else m.attributeRanges)[a].token] = a

    # ---- types ----------------------------------------------------------------------------------
    def type_at(self, address):
        t = self._types.get(address)
        if t is None:
            data, attrs, kind, bits = struct.unpack_from('<QHBB', self.bin.data, self.bin.at(address))
            t = self._types[address] = Type(kind, data, attrs, bool(bits & self.byref_bit))
        return t

    def type(self, index):
        return self.type_at(self.type_pointers[index])

    def inst_args(self, address):
        if not address: return []
        count, argv = struct.unpack_from('<QQ', self.bin.data, self.bin.at(address))
        return [self.type_at(p) for p in self.bin.array(argv, count & 0xFFFFFFFF)]

    def definition(self, t):
        """Type definition index behind a class, struct or generic instance, else None."""
        if t.kind in (CLASS, VALUETYPE): return t.data
        if t.kind == GENERICINST: return self.generic_definition(self.bin.u64(t.data))
        return None

    def generic_definition(self, word):
        """A generic instance names its definition by number, or by the address of its type since version 27."""
        return word & 0xFFFFFFFF if self.meta.version < 27 else self.type_at(word).data

    def enum_base(self, type_index):
        d = self.meta.types[self.type(type_index).data]
        return self.type(d.element).kind

    def outer(self, index):
        d = self.meta.types[index].declaring
        return self.type(d).data if d >= 0 else None

    def generic_names(self, container):
        if container < 0: return []
        c = self.meta.genericContainers[container]
        return [re.sub(r'\W', '_', self.meta.string(self.meta.genericParams[i].name)) for i in range(c.start, c.start + c.count)]

    def simple_name(self, index):
        return re.sub(r'\W', '_', self.meta.string(self.meta.types[index].name).split('`')[0])  # compilers use names C# cannot spell

    def full_name(self, index, args=None):
        """C# name of a type definition, with generic arguments spread over the nested levels."""
        chain = []
        while index is not None:
            chain.append(index)
            index = self.outer(index)
        chain.reverse()
        ns, parts, used = self.meta.string(self.meta.types[chain[0]].ns), [], 0
        for i in chain:
            names = self.generic_names(self.meta.types[i].container)
            own = (args if args is not None else names)[used:len(names)]
            used = max(used, len(names))
            simple = self.simple_name(i)
            parts.append(('@' if simple in RESERVED else '') + simple + ('<%s>' % ', '.join(own) if own else ''))
        return (ns + '.' if ns else '') + '.'.join(parts)

    def name(self, t):
        key = t
        if key in self._names: return self._names[key]
        if t.kind in IL2CPP: s = IL2CPP[t.kind]
        elif t.kind in (CLASS, VALUETYPE): s = self.full_name(t.data); s = KEYWORDS.get(s, s)
        elif t.kind == SZARRAY: s = self.name(self.type_at(t.data)) + '[]'
        elif t.kind == PTR: s = self.name(self.type_at(t.data)) + '*'
        elif t.kind == ARRAY:
            etype, rank = struct.unpack_from('<QB', self.bin.data, self.bin.at(t.data))
            s = self.name(self.type_at(etype)) + '[' + ',' * (rank - 1) + ']'
        elif t.kind == GENERICINST:
            definition, inst = struct.unpack_from('<QQ', self.bin.data, self.bin.at(t.data))
            args = [self.name(a._replace(byref=False)) for a in self.inst_args(inst)]
            s = self.full_name(self.generic_definition(definition), args)
            if s.startswith('System.Nullable<'): s = args[0] + '?'
        elif t.kind in (VAR, MVAR): s = re.sub(r'\W', '_', self.meta.string(self.meta.genericParams[t.data].name))
        elif t.kind == FNPTR: s = 'System.IntPtr'
        else: s = 'UNKNOWN_%d' % t.kind
        self._names[key] = s
        return s

    # ---- members --------------------------------------------------------------------------------
    def load_stubs(self, folder):
        """Struct methods of older versions are listed by stubs; native found the methods themselves."""
        path = os.path.join(folder, 'stubs.tsv')
        if os.path.exists(path):
            for line in open(path): a, b = line.split(); self.moved[int(a, 16)] = int(b, 16)

    def header(self, index):
        """Bytes in front of the struct that a method's code is handed: a stub without its method gets the boxed struct."""
        return 0x10 if self.moved.get(self.listed_address(index)) == 0 else 0

    def stubbed(self):
        """Do the tables list struct methods by stubs that skip the header of a boxed struct?"""
        m, n = self.meta, 0
        for i, x in enumerate(m.methods):
            if m.types[x.declaring].bits & 1 and not x.flags & 0x10:
                o = self.bin.at(self.listed_address(i))
                n += o is not None and self.bin.data[o:o + 5] == b'\x48\x83\xC1\x10\xE9'
        return n > 20

    def method_address(self, index):
        a = self.listed_address(index)
        return self.moved.get(a) or a

    def listed_address(self, index):
        m = self.meta.methods[index]
        if self.old: return self.method_pointers[m.methodIndex] if m.methodIndex >= 0 else 0
        table = self.modules.get(self.meta.string(self.meta.images[self.type_image[m.declaring]].name))
        rid = m.token & 0xFFFFFF
        return table[1][rid - 1] if table and 0 < rid <= len(table[1]) else 0

    def generic_data(self, image, token):
        """What shared generic code of a type or method looks up at run time: [(kind, index)], kind 1 type, 2 class, 3 method, 5 constrained call."""
        if not hasattr(self, '_generic') and self.old:
            m, self._generic = self.meta, {}
            rows = [(self.type_image[i], x) for i, x in enumerate(m.types)] + [(self.type_image[x.declaring], x) for x in m.methods]
            for i, x in rows:
                if x.rgctxCount > 0: self._generic[m.string(m.images[i].name), x.token] = [tuple(r) for r in m.rgctxEntries[x.rgctxStart:x.rgctxStart + x.rgctxCount]]
        if not hasattr(self, '_generic'):
            self._generic, b = {}, self.bin
            for name, (at, _) in self.modules.items():
                n, ranges, count, rows = struct.unpack_from('<4Q', b.data, b.at(at) + 0x40)
                for i in range(n if n < 100000 and b.at(ranges) else 0):
                    tok, first, size = struct.unpack_from('<Iii', b.data, b.at(ranges) + 12 * i)
                    out = []
                    for k in range(first, first + size):
                        kind, _, data = struct.unpack_from('<iiQ', b.data, b.at(rows) + 16 * k)
                        out.append((kind, struct.unpack_from('<i', b.data, b.at(data))[0] if b.at(data) else -1))
                    self._generic[name, tok] = out
        return self._generic.get((self.meta.string(self.meta.images[image].name), token), ())

    def field_offset(self, type_index, position):
        table = self.field_offset_tables[type_index]
        if not table: return -1
        at = self.bin.at(table)
        return struct.unpack_from('<i', self.bin.data, at + 4 * position)[0] if at is not None else 0  # a table of zeros takes no room in the file

    def generic_methods(self):
        """(address, method index, class arguments, method arguments) of every compiled generic instance."""
        table, count = self.generic_table
        o = self.bin.at(table)
        width = 3 if self.meta.version < 27 else 4
        for spec, pointer, *_ in struct.iter_unpack('<%di' % width, self.bin.data[o:o + 4 * width * count]):
            method, cls, own = self.method_specs[spec]
            if 0 <= pointer < len(self.generic_pointers):
                a = self.generic_pointers[pointer]
                yield (self.moved.get(a) or a, method,
                       self.inst_args(self.generic_insts[cls]) if cls >= 0 else [],
                       self.inst_args(self.generic_insts[own]) if own >= 0 else [])

    def spec(self, index):
        method, cls, own = self.method_specs[index]
        return (method, self.inst_args(self.generic_insts[cls]) if cls >= 0 else [],
                self.inst_args(self.generic_insts[own]) if own >= 0 else [])

    def initial(self, field):
        """The bytes a constant array is filled from."""
        d = self.field_default.get(field)
        if d is None or d.data < 0: return None
        at, size = self.meta.sections['defaultData'][:2]
        return self.meta.data[at + d.data:at + size]

    def constant(self, default):
        if default is None or default.data < 0: return None
        t = self.type(default.type)
        blob = Blob(self, self.meta.sections['defaultData'][0] + default.data)
        kind = t.kind
        if kind == VALUETYPE:
            if not self.meta.types[t.data].bits & 2: return None
            kind = self.type(self.meta.types[t.data].element).kind
        return blob.value(kind)

    def attributes(self, image, token):
        a = self.attribute_range.get((image, token))
        if a is None: return []
        if self.old: return self._old_attributes(a)
        return Blob(self, self.meta.sections['attributeData'][0] + self.meta.attributeRanges[a].start).attributes()

    def _old_attributes(self, a):
        """The attributes of older versions are made by code; the metadata only knows their classes. Those that need no values are complete."""
        m, out = self.meta, []
        x = m.attributeInfo[a]
        for i in struct.unpack_from('<%di' % x.count, m.data, m.sections['attributeTypes'][0] + 4 * x.start):
            d = self.definition(self.type(i))
            t = m.types[d] if d is not None else None
            for k in range(t.methodStart, t.methodStart + t.methodCount) if t else ():
                if m.string(m.methods[k].name) == '.ctor' and not m.methods[k].paramCount and m.methods[k].flags & 7 == 6: out.append((k, [], [])); break
        return out

    def usages(self):
        """(address, kind, index) of every lazily resolved global the code refers to."""
        if self.meta.version < 27:
            seen = set()
            for target, source in self.meta.usagePairs:
                if target not in seen and source >> 29 in USAGE and target < len(self.usage_table):
                    seen.add(target)
                    yield self.usage_table[target], USAGE[source >> 29], source & 0x1FFFFFFF
            return
        for _, va, _, raw, rsize, flags in self.bin.sections:
            if flags & 0x20000000 or not flags & 0x80000000: continue
            words = struct.unpack_from('<%dQ' % (rsize // 8), self.bin.data, raw)
            for i, v in enumerate(words):
                if v & 1 and v < 1 << 32 and v >> 29 in USAGE:
                    yield self.bin.base + va + 8 * i, USAGE[v >> 29], (v & 0x1FFFFFFF) >> 1
