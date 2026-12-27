"""Writes a .NET reference assembly (declarations only) from the game's metadata, so a C# compiler can check recovered code."""
import struct
from .program import ARRAY, CLASS, FNPTR, GENERICINST, MVAR, PTR, SZARRAY, VALUETYPE, VAR

T = dict(Module=0, TypeRef=1, TypeDef=2, Field=4, Method=6, Param=8, InterfaceImpl=9, MemberRef=10, Constant=11, CustomAttribute=12, EventMap=18,
         Event=20, PropertyMap=21, Property=23, MethodSemantics=24, MethodImpl=25, TypeSpec=27, Assembly=32, NestedClass=41, GenericParam=42, GenericParamConstraint=44)
CODED = {'TypeDefOrRef': (2, ['TypeDef', 'TypeRef', 'TypeSpec']), 'HasConstant': (2, ['Field', 'Param', 'Property']),
         'HasCustomAttribute': (5, ['Method', 'Field', 'TypeRef', 'TypeDef', 'Param', 'InterfaceImpl', 'MemberRef', 'Module', None, 'Property', 'Event',
                                    None, None, 'TypeSpec', 'Assembly', None, None, None, None, 'GenericParam', 'GenericParamConstraint']),
         'CustomAttributeType': (3, [None, None, 'Method', 'MemberRef']), 'HasSemantics': (1, ['Event', 'Property']),
         'TypeOrMethodDef': (1, ['TypeDef', 'Method']), 'MethodDefOrRef': (1, ['Method', 'MemberRef']), 'MemberRefParent': (3, ['TypeDef', 'TypeRef', None, 'Method', 'TypeSpec']),
         'ResolutionScope': (2, ['Module'])}
COLUMNS = {'Module': 'H S G G G', 'TypeRef': '@ResolutionScope S S', 'TypeDef': 'I S S @TypeDefOrRef #Field #Method', 'Field': 'H S B', 'Method': 'I H H S B #Param',
           'Param': 'H H S', 'InterfaceImpl': '#TypeDef @TypeDefOrRef', 'MemberRef': '@MemberRefParent S B', 'Constant': 'H @HasConstant B',
           'CustomAttribute': '@HasCustomAttribute @CustomAttributeType B', 'EventMap': '#TypeDef #Event', 'Event': 'H S @TypeDefOrRef', 'PropertyMap': '#TypeDef #Property',
           'Property': 'H S B', 'MethodSemantics': 'H #Method @HasSemantics', 'MethodImpl': '#TypeDef @MethodDefOrRef @MethodDefOrRef', 'TypeSpec': 'B',
           'Assembly': 'I H H H H I B S S', 'NestedClass': '#TypeDef #TypeDef', 'GenericParam': 'H H @TypeOrMethodDef S', 'GenericParamConstraint': '#GenericParam @TypeDefOrRef'}
KEEP = {'System.ParamArrayAttribute', 'System.Runtime.CompilerServices.ExtensionAttribute', 'System.Runtime.CompilerServices.IsReadOnlyAttribute',
        'System.Runtime.CompilerServices.IsByRefLikeAttribute', 'System.Reflection.DefaultMemberAttribute', 'System.FlagsAttribute', 'System.AttributeUsageAttribute'}


def compressed(n): return bytes([n]) if n < 0x80 else struct.pack('>H', n | 0x8000) if n < 0x4000 else struct.pack('>I', n | 0xC0000000)


class Heap:
    def __init__(self): self.data, self.known = bytearray(b'\0'), {b'': 0}

    def add(self, b, prefix=False):
        if b not in self.known:
            self.known[b] = len(self.data)
            self.data += compressed(len(b)) + b if prefix else b + b'\0'
        return self.known[b]


class Writer:
    """All types of the chosen assemblies in one file. With open_access every member is public, so inlined code that touches private fields still binds."""
    def __init__(self, program, images, open_access=True):
        self.p, self.m, self.open = program, program.meta, open_access
        m = self.m
        self.rows = {k: [] for k in T}
        self.strings, self.blobs, self.specs = Heap(), Heap(), {}
        self.types, seen = [], set()
        for i in images:
            image = m.images[i]
            for t in range(image.typeStart, image.typeStart + image.typeCount):
                if m.types[t].declaring < 0:
                    name = (m.string(m.types[t].ns), m.string(m.types[t].name))
                    if name in seen: continue
                    seen.add(name)
                self.types.append(t)
        inside = set(self.types)  # nested types of a skipped duplicate go too
        self.types = [t for t in self.types if self.kept(t, inside)]
        self.row_of = {t: n + 2 for n, t in enumerate(self.types)}
        self.by_name = {program.full_name(t).split('<')[0]: t for t in self.types}

    def kept(self, t, inside):
        while t is not None:
            if t not in inside: return False
            t = self.p.outer(t)
        return True

    def s(self, text): return self.strings.add(text.encode('utf-8', 'surrogatepass'))
    def b(self, data): return self.blobs.add(data, True)

    # ---- signatures -----------------------------------------------------------------------------
    def sig(self, t, byref=None):
        out = b'\x10' if (t.byref if byref is None else byref) else b''
        if t.kind in (CLASS, VALUETYPE):
            row = self.row_of.get(t.data)
            if row is None: return out + b'\x1c'
            full = self.p.full_name(t.data)
            code = {'System.Object': 0x1c, 'System.String': 0x0e}.get(full)
            return out + (bytes([code]) if code else bytes([0x11 if self.m.types[t.data].bits & 1 else 0x12]) + compressed(row << 2))
        if t.kind == SZARRAY: return out + b'\x1d' + self.sig(self.p.type_at(t.data), False)
        if t.kind == PTR: return out + b'\x0f' + self.sig(self.p.type_at(t.data), False)
        if t.kind == ARRAY:
            item, rank = struct.unpack_from('<QB', self.p.bin.data, self.p.bin.at(t.data))
            return out + b'\x14' + self.sig(self.p.type_at(item), False) + compressed(rank) + b'\0\0'
        if t.kind == GENERICINST:
            definition, inst = self.p.definition(t), self.p.inst_args(self.p.bin.u64(t.data, 1))
            row = self.row_of.get(definition)
            if row is None: return out + b'\x1c'
            return out + bytes([0x15, 0x11 if self.m.types[definition].bits & 1 else 0x12]) + compressed(row << 2) + compressed(len(inst)) + b''.join(self.sig(a, False) for a in inst)
        if t.kind in (VAR, MVAR): return out + bytes([0x13 if t.kind == VAR else 0x1e]) + compressed(self.m.genericParams[t.data].num)
        if t.kind == FNPTR: return out + b'\x18'
        return out + bytes([t.kind])

    def modified(self, image, parameter, attrs):
        """C# marks 'in' parameters of virtual methods in the signature, which the game's metadata leaves out."""
        row = self.row_of.get(self.by_name.get('System.Runtime.InteropServices.InAttribute'))
        if not attrs & 0x40 or not row or not self.p.type(parameter.type).byref: return b''
        names = [self.p.full_name(self.m.methods[c].declaring) for c, _, _ in self.p.attributes(image, parameter.token)]
        return b'\x1f' + compressed(row << 2) if 'System.Runtime.CompilerServices.IsReadOnlyAttribute' in names else b''

    def ref(self, t):
        """TypeDefOrRef token for a type."""
        if t.kind in (CLASS, VALUETYPE, 28, 14) or t.kind in (1, 2):
            row = self.row_of.get(t.data) if t.kind in (CLASS, VALUETYPE) else self.row_of.get(self.by_name.get({28: 'System.Object', 14: 'System.String'}.get(t.kind)))
            return ('TypeDef', row) if row else (None, 0)
        sig = self.sig(t, False)
        if sig not in self.specs:
            self.rows['TypeSpec'].append((self.b(sig),)); self.specs[sig] = len(self.rows['TypeSpec'])
        return ('TypeSpec', self.specs[sig])

    # ---- tables ---------------------------------------------------------------------------------
    def custom(self, owner, image, token):
        for ctor, args, named in self.p.attributes(image, token):
            name = self.p.full_name(self.m.methods[ctor].declaring)
            if name not in KEEP: continue
            if name == 'System.Reflection.DefaultMemberAttribute':
                if not args or not isinstance(args[0], str): continue
                text = args[0].encode(); value = b'\1\0' + compressed(len(text)) + text + b'\0\0'
            elif name == 'System.AttributeUsageAttribute':
                value = b'\1\0' + struct.pack('<iH', getattr(args[0], 'value', 0x7FFF), len(named))
                for key, v in named: value += b'\x54\x02' + compressed(len(key)) + key.encode() + bytes([bool(v)])
            else: value = b'\1\0\0\0'
            self.pending.append((owner, ctor, value))

    def constant(self, owner, default):
        v, t = self.p.constant(default), self.p.type(default.type)
        kind = t.kind
        if kind == VALUETYPE:
            if not self.m.types[t.data].bits & 2: return
            kind = self.p.type(self.m.types[t.data].element).kind
        fmt = {2: '?', 3: 'H', 4: 'b', 5: 'B', 6: 'h', 7: 'H', 8: 'i', 9: 'I', 10: 'q', 11: 'Q', 12: 'f', 13: 'd'}.get(kind)
        if v is None: kind, data = 0x12, b'\0\0\0\0'
        elif kind == 14: data = v.encode('utf-16-le', 'surrogatepass')
        elif fmt: data = struct.pack('<' + fmt, v)
        else: return
        self.rows['Constant'].append((kind, owner, self.b(data)))

    def build(self):
        p, m, rows = self.p, self.m, self.rows
        self.pending, method_row, generic_owners = [], {}, []
        rows['Module'].append((0, self.s('Game.dll'), 1, 0, 0))
        rows['Assembly'].append((0x8004, 4, 0, 0, 0, 0, 0, self.s('Game'), 0))
        rows['TypeDef'].append((0, self.s('<Module>'), 0, (None, 0), 1, 1))
        for t in self.types:
            x, image = m.types[t], p.type_image[t]
            row = self.row_of[t]
            flags = x.flags & ~0x2000
            if self.open: flags = flags & ~7 | (2 if x.declaring >= 0 else 1)
            parent = self.ref(p.type(x.parent)) if x.parent >= 0 else (None, 0)
            rows['TypeDef'].append((flags, self.s(m.string(x.name)), self.s(m.string(x.ns)) if x.declaring < 0 else 0, parent, len(rows['Field']) + 1, len(rows['Method']) + 1))
            if x.declaring >= 0: rows['NestedClass'].append((row, self.row_of[p.outer(t)]))
            self.custom(('TypeDef', row), image, x.token)
            if x.container >= 0: generic_owners.append((x.container, ('TypeDef', row)))
            for k in range(x.interfaceCount): rows['InterfaceImpl'].append((row, self.ref(p.type(m.interfaces[x.interfaceStart + k]))))
            taken = {m.string(q.name) for q in m.events[x.eventStart:x.eventStart + x.eventCount]} if x.eventCount else ()
            for f in range(x.fieldStart, x.fieldStart + x.fieldCount):
                ft = p.type(m.fields[f].type)
                attrs = ft.attrs & 0x7FFF & ~0x3100
                if self.open: attrs = attrs & ~7 & ~0x20 | (1 if m.string(m.fields[f].name) in taken else 6)  # the field behind an event has the event's name
                if f in p.field_default and attrs & 0x40: attrs |= 0x8000
                rows['Field'].append((attrs, self.s(m.string(m.fields[f].name)), self.b(b'\x06' + self.sig(ft, False))))
                if attrs & 0x8000: self.constant(('Field', len(rows['Field'])), p.field_default[f])
            for i in range(x.methodStart, x.methodStart + x.methodCount) if x.methodCount else ():
                y = m.methods[i]
                attrs = y.flags & ~0x2000
                name = m.string(y.name)
                if self.open and '.' not in name.lstrip('.') and not attrs & 0x40: attrs = attrs & ~7 | 6
                elif self.open and '.' not in name.lstrip('.') and attrs & 7 < 4: attrs = attrs & ~7 | 6
                method_row[i] = len(rows['Method']) + 1
                sig = bytes([(0 if attrs & 0x10 else 0x20) | (0x10 if y.container >= 0 else 0)])
                if y.container >= 0:
                    sig += compressed(m.genericContainers[y.container].count); generic_owners.append((y.container, ('Method', method_row[i])))
                params = [m.parameters[y.paramStart + k] for k in range(y.paramCount)]
                sig += compressed(len(params)) + self.sig(p.type(y.returns)) + b''.join(self.modified(image, q, attrs) + self.sig(p.type(q.type)) for q in params)
                iflags = y.iflags & ~0x1000 | (0 if not self.special(t) else 3)
                rows['Method'].append((0, iflags, attrs, self.s(name), self.b(sig), len(rows['Param']) + 1))
                self.custom(('Method', method_row[i]), image, y.token)
                for k, q in enumerate(params):
                    pa = p.type(q.type).attrs & 0x13
                    default = p.param_default.get(y.paramStart + k)
                    if default is not None: pa |= 0x1010
                    rows['Param'].append((pa, k + 1, self.s(m.string(q.name))))
                    if default is not None: self.constant(('Param', len(rows['Param'])), default)
                    self.custom(('Param', len(rows['Param'])), image, q.token)
            lost = {}  # getters of attribute properties are stripped, yet C# demands them for named arguments
            if m.string(x.name).endswith('Attribute') and x.propertyCount:
                for q in m.properties[x.propertyStart:x.propertyStart + x.propertyCount]:
                    if q.getter >= 0: continue
                    value = m.parameters[m.methods[x.methodStart + q.setter].paramStart]
                    rows['Method'].append((0, 0, 0x886, self.s('get_' + m.string(q.name)), self.b(b'\x20\0' + self.sig(p.type(value.type))), len(rows['Param']) + 1))
                    lost[q.name] = len(rows['Method'])
            if x.propertyCount:
                rows['PropertyMap'].append((row, len(rows['Property']) + 1))
                for q in m.properties[x.propertyStart:x.propertyStart + x.propertyCount]:
                    lead = m.methods[x.methodStart + (q.getter if q.getter >= 0 else q.setter)]
                    count = lead.paramCount - (0 if q.getter >= 0 else 1)
                    ps = [p.type(m.parameters[lead.paramStart + k].type) for k in range(lead.paramCount)]
                    result = p.type(lead.returns) if q.getter >= 0 else ps[-1]
                    sig = bytes([8 | (0 if lead.flags & 0x10 else 0x20)]) + compressed(count) + self.sig(result) + b''.join(self.sig(a) for a in ps[:count])
                    rows['Property'].append((0, self.s(m.string(q.name)), self.b(sig)))
                    if q.name in lost: rows['MethodSemantics'].append((2, lost[q.name], ('Property', len(rows['Property']))))
                    for kind, i in ((2, q.getter), (1, q.setter)):
                        if i >= 0: rows['MethodSemantics'].append((kind, method_row[x.methodStart + i], ('Property', len(rows['Property']))))
            if x.eventCount:
                rows['EventMap'].append((row, len(rows['Event']) + 1))
                for q in m.events[x.eventStart:x.eventStart + x.eventCount]:
                    rows['Event'].append((0, self.s(m.string(q.name)), self.ref(p.type(q.type))))
                    for kind, i in ((8, q.add), (16, q.remove)):
                        if i >= 0: rows['MethodSemantics'].append((kind, method_row[x.methodStart + i], ('Event', len(rows['Event']))))
        self.method_row = method_row
        for owner, ctor, value in self.pending:
            if ctor in method_row: rows['CustomAttribute'].append((owner, ('Method', method_row[ctor]), self.b(value)))
        bits = {'TypeDef': 0, 'Method': 1}
        generic_owners.sort(key=lambda g: g[1][1] << 1 | bits[g[1][0]])
        for container, owner in generic_owners:
            c = m.genericContainers[container]
            for i in range(c.start, c.start + c.count):
                g = m.genericParams[i]
                rows['GenericParam'].append((g.num, g.flags, owner, self.s(m.string(g.name))))
                for k in range(g.constraintStart, g.constraintStart + g.constraintCount):
                    rows['GenericParamConstraint'].append((len(rows['GenericParam']), self.ref(p.type(m.genericConstraints[k]))))
        return self.encode()

    def special(self, t):
        parent = self.m.types[t].parent
        return parent >= 0 and self.p.name(self.p.type(parent)) == 'System.MulticastDelegate'

    # ---- file -----------------------------------------------------------------------------------
    def encode(self):
        rows, wide = self.rows, lambda n: n >= 0x10000
        code = {k: {name: i for i, name in enumerate(v[1]) if name} for k, v in CODED.items()}
        for name, column in (('Constant', 1), ('CustomAttribute', 0), ('MethodSemantics', 2)):
            kind = dict(Constant='HasConstant', CustomAttribute='HasCustomAttribute', MethodSemantics='HasSemantics')[name]
            rows[name].sort(key=lambda r: r[column][1] << CODED[kind][0] | code[kind][r[column][0]])
        rows['InterfaceImpl'].sort(key=lambda r: (r[0], r[1][1] << 2 | code['TypeDefOrRef'].get(r[1][0], 0)))
        rows['NestedClass'].sort()
        tables = [k for k in sorted(T, key=T.get) if rows[k]]
        sizes = [4 if wide(len(self.strings.data)) else 2, 2, 4 if wide(len(self.blobs.data)) else 2]
        body = bytearray()
        for k in tables:
            layout, out = COLUMNS[k].split(), []
            for c in layout:
                if c == 'H': out.append('H')
                elif c == 'I': out.append('I')
                elif c in 'SGB': out.append('I' if sizes['SGB'.index(c)] == 4 else 'H')
                elif c[0] == '#': out.append('I' if wide(len(rows[c[1:]])) else 'H')
                else:
                    shift, names = CODED[c[1:]]
                    out.append('I' if any(n and len(rows[n]) >= 1 << (16 - shift) for n in names) else 'H')
            pack = struct.Struct('<' + ''.join(out))
            for r in rows[k]:
                body += pack.pack(*[(v[1] << CODED[c[1:]][0] | code[c[1:]].get(v[0], 0)) if c[0] == '@' else v for c, v in zip(layout, r)])
        heap = (1 if sizes[0] == 4 else 0) | (4 if sizes[2] == 4 else 0)
        valid = sum(1 << T[k] for k in tables)
        ordered = sum(1 << T[k] for k in ('InterfaceImpl', 'Constant', 'CustomAttribute', 'MethodSemantics', 'NestedClass', 'GenericParam', 'GenericParamConstraint', 'MethodImpl'))
        stream = struct.pack('<IBBBBQQ', 0, 2, 0, heap, 1, valid, ordered) + b''.join(struct.pack('<I', len(rows[k])) for k in tables) + body
        pad = lambda b: bytes(b) + b'\0' * (-len(b) % 4)
        streams = [(b'#~', pad(stream)), (b'#Strings', pad(self.strings.data)), (b'#US', b'\0\0\0\0'), (b'#GUID', b'il2csreference00'), (b'#Blob', pad(self.blobs.data))]
        version = b'v4.0.30319\0\0'
        head = struct.pack('<IHHII', 0x424A5342, 1, 1, 0, len(version)) + version + struct.pack('<HH', 0, len(streams))
        at = len(head) + sum(8 + len(pad(n + b'\0')) for n, _ in streams)
        directory = b''
        for n, d in streams:
            directory += struct.pack('<II', at, len(d)) + pad(n + b'\0'); at += len(d)
        meta = head + directory + b''.join(d for _, d in streams)
        cli = struct.pack('<IHHIIII', 72, 2, 5, 0x2000 + 72, len(meta), 1, 0) + b'\0' * 48
        text = cli + meta
        raw = -(-len(text) // 512) * 512
        image = -(-len(text) // 0x2000) * 0x2000 + 0x2000
        optional = struct.pack('<HBBIIIIIIIIIHHHHHHIIIIHHIIIIII', 0x10B, 11, 0, raw, 0, 0, 0, 0x2000, image, 0x400000, 0x2000, 512, 4, 0, 0, 0, 4, 0, 0, image, 512, 0, 3, 0x8540,
                               0x100000, 0x1000, 0x100000, 0x1000, 0, 16) + b'\0' * (14 * 8) + struct.pack('<II', 0x2000, 72) + b'\0' * 8
        coff = struct.pack('<HHIIIHH', 0x14C, 1, 0, 0, 0, len(optional), 0x2102)
        section = struct.pack('<8sIIIIIIHHI', b'.text', len(text), 0x2000, raw, 512, 0, 0, 0, 0, 0x60000020)
        dos = b'MZ' + b'\0' * 58 + struct.pack('<I', 0x80) + b'\0' * 64
        front = dos + b'PE\0\0' + coff + optional + section
        return front + b'\0' * (512 - len(front)) + text + b'\0' * (raw - len(text))
