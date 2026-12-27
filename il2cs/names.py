"""C# spelling of types and members, and the signatures of methods."""
import re
from .program import IL2CPP, KEYWORDS, RESERVED
from .unscramble import ACCESSOR

SHARED = {'System.SByteEnum': 'sbyte', 'System.ByteEnum': 'byte', 'System.Int16Enum': 'short', 'System.UInt16Enum': 'ushort', 'System.Int32Enum': 'int',
          'System.UInt32Enum': 'uint', 'System.Int64Enum': 'long', 'System.UInt64Enum': 'ulong'}  # stand for all enums of one size in shared code
CHAR = {'\n': '\\n', '\r': '\\r', '\t': '\\t', '\0': '\\0', "'": "\\'", '\\': '\\\\'}


def legal(name):
    """Compilers give their own members names C# cannot spell."""
    if not re.fullmatch(r'\w+', name): name = re.sub(r'\W', '_', name)
    if name[:1].isdigit(): name = '_' + name
    return '@' + name if name in RESERVED else name


def dotted(name):
    """Is it the name of an interface with one of its members?"""
    return '.' in name and not name.startswith(('<', '.'))


def parameter(name, position): return legal(name) if name else 'p%d' % position


def orphan(meta, index):
    """The accessor of a property that is not in the list of properties: (…, 'get' or 'set', name)."""
    x = meta.methods[index]
    if not x.flags & 0x40: return None
    a = ACCESSOR.fullmatch(meta.string(x.name))
    return a and (index, a[1], a[2]) if a and x.paramCount == (a[1] == 'set') + (a[2] == 'Item') else None


class Signature:
    __slots__ = ('index', 'cls', 'own', 'name', 'static', 'params', 'returns', 'owner', 'flags', 'ref')

    def __repr__(self): return '%s.%s' % (self.owner, self.name)


class Names:
    def __init__(self, world):
        self.w, self.p, self.m = world, world.p, world.m
        self._text, self._sig, self._property, self._getter = {}, {}, {}, {}
        self._usual, self.alias = self._text, {}
        self.game, self.scope = set(), []

    def stand_in(self, item):
        """Code made for enums of one size stands for the type parameter itself."""
        index, cls, own = item
        x = self.m.methods[index]
        self.alias = {}
        for given, vs in ((cls, self.w.variables(self.m.types[x.declaring].container)), (own, self.w.variables(x.container))):
            for a, v in zip(given, vs):
                if a != v and a[0] == 'prim' and a[1] != 28 and not self.mentioned(index, a): self.alias[a] = v[1]
                if a[0] == 'def' and self.m.string(self.m.types[a[1]].name).endswith('Enum') and self.m.string(self.m.types[a[1]].ns) == 'System': self.alias[a] = v[1]
                elif a != v and a[0] == 'def' and self.w.is_value(a) and not self.w.foreign(a[1]): self.alias[a] = v[1]  # the only code there is was made for this struct
        self.scope = [v for vs in (cls, own) for v in vs if v[0] == 'var' and self.w.constraints(v)]
        self._text = {} if self.alias or self.scope else self._usual

    def mentioned(self, index, t):
        """Do the declarations of a method or of its class use this type by itself?"""
        x = self.m.methods[index]
        d = self.m.types[x.declaring]
        kinds = [self.m.fields[i].type for i in range(d.fieldStart, d.fieldStart + d.fieldCount)] if d.fieldCount else []
        kinds += [x.returns] + [self.m.parameters[i].type for i in range(x.paramStart, x.paramStart + x.paramCount)]
        return any(self.w.p.type(k).kind == t[1] for k in kinds)

    def asks(self, v):
        """What a type parameter demands, without its name."""
        key = ('asks', v)
        if key not in self._getter: self._getter[key] = {str(c).replace(str(v), '#') for c in self.w.constraints(v)}
        return self._getter[key]

    def type(self, t):
        if t not in self._text: self._text[t] = self._type(t)
        return self._text[t]

    def _type(self, t):
        k = t[0]
        if t in self.alias: return self.alias[t]
        if k == 'prim': return IL2CPP[t[1]]
        if k == 'var': return t[1]
        if k == 'array':
            inner = self.type(t[1])
            at = inner.find('[') if t[1][0] in ('array', 'marray') else -1
            return inner + '[]' if at < 0 else inner[:at] + '[]' + inner[at:]
        if k == 'marray': return self.type(t[1]) + '[,]'
        if k == 'ptr': return self.type(t[1]) + '*'
        if k in ('class', 'statics'): return '%s of %s' % (k, self.type(t[1]))
        args = [self.type(a) for a in t[2]]
        if self.scope and ('prim', 28) in t[2]:  # shared code calls them all object; where that is not allowed, only one of the type parameters may be meant
            for k, v in enumerate(self.w.variables(self.m.types[t[1]].container)):
                if k < len(args) and t[2][k] == ('prim', 28) and self.asks(v):
                    fits = [x for x in self.scope if self.asks(v) <= self.asks(x)]
                    if len(fits) == 1: args[k] = fits[0][1]
        s = self.p.full_name(t[1], args)
        s = SHARED.get(s, s)
        if s.startswith('System.Nullable<') and args: return args[0] + '?'
        return KEYWORDS.get(s, s)

    def signature(self, index, cls=(), own=()):
        key = (index, cls, own)
        s = self._sig.get(key)
        if s is None:
            x, w = self.m.methods[index], self.w
            s = self._sig[key] = Signature()
            n = len(self.p.generic_names(self.m.types[x.declaring].container))
            if len(cls) < n: cls = cls + (('prim', 28),) * (n - len(cls))
            s.index, s.cls, s.own, s.name, s.flags = index, cls[:n], own, self.m.string(x.name), x.flags
            s.static, s.owner = bool(x.flags & 0x10), w.plain(('def', x.declaring, cls[:n]))
            r = self.p.type(x.returns)
            s.returns, s.ref = w.plain(w.native.bind(r, cls, own)), r.byref
            s.params = []
            for i in range(x.paramStart, x.paramStart + x.paramCount):
                t = self.p.type(self.m.parameters[i].type)
                mode = ('out' if t.attrs & 3 == 2 else 'in' if self.reads_only(x, i) else 'ref') if t.byref else ''
                b = w.native.bind(t, cls, own)
                s.params.append((('ptr', w.plain(b[1])) if mode else w.plain(b), mode, parameter(self.m.string(self.m.parameters[i].name), i - x.paramStart)))
        return s

    def reads_only(self, method, i):
        """Is this parameter written 'in'?"""
        image = self.p.type_image[method.declaring]
        if image in getattr(self.w, 'scrambled', ()): return False  # there it is written 'ref', see Outline.loose
        return any(self.p.full_name(self.m.methods[c].declaring) == 'System.Runtime.CompilerServices.IsReadOnlyAttribute' for c, _, _ in self.p.attributes(image, self.m.parameters[i].token))

    def accessor(self, index):
        """('get' or 'set', property name) of a property method, ('add' or 'remove', event name) of an event method."""
        owner = self.m.methods[index].declaring
        if owner not in self._property:
            t, rows = self.m.types[owner], {}
            for x in self.m.properties[t.propertyStart:t.propertyStart + t.propertyCount] if t.propertyCount else ():
                if x.getter >= 0: rows[t.methodStart + x.getter] = ('get', self.m.string(x.name))
                if x.setter >= 0: rows[t.methodStart + x.setter] = ('set', self.m.string(x.name))
            for x in self.m.events[t.eventStart:t.eventStart + t.eventCount] if t.eventCount else ():
                if x.add >= 0: rows[t.methodStart + x.add] = ('add', self.m.string(x.name))
                if x.remove >= 0: rows[t.methodStart + x.remove] = ('remove', self.m.string(x.name))
            for i in range(t.methodStart, t.methodStart + t.methodCount) if t.methodCount else ():  # scrambled code has lost its properties
                if i not in rows: rows.update({i: (a[1], a[2]) for a in (orphan(self.m, i),) if a})
            self._property[owner] = rows
        return self._property[owner].get(index)

    def constant(self, owner, field):
        """The public property behind which a library keeps this private static field: Vector3.zeroVector is Vector3.zero."""
        key = ('constant', owner, field)
        if key not in self._getter:
            t, m, out = self.m.types[owner], self.m, None
            f = next((f for f in range(t.fieldStart, t.fieldStart + t.fieldCount) if m.string(m.fields[f].name) == field), None)
            if f is not None and self.p.type(m.fields[f].type).attrs & 7 != 6:
                for x in m.properties[t.propertyStart:t.propertyStart + t.propertyCount] if t.propertyCount else ():
                    name = m.string(x.name)
                    if x.getter < 0 or not m.methods[t.methodStart + x.getter].flags & 0x10 or m.methods[t.methodStart + x.getter].paramCount: continue
                    if re.fullmatch(r'(?:[ms]?_|k)?%s(?:Vector|Quaternion|Matrix)?' % re.escape(name), field, re.I): out = name
            self._getter[key] = out
        return self._getter[key]

    def home(self, owner, field):
        """The class that declares a field: Selectable for the m_Colors of a Button."""
        m = self.m
        for a in self.w.ancestry(owner):
            if a[0] != 'def': continue
            t = m.types[a[1]]
            if any(m.string(m.fields[f].name) == field for f in range(t.fieldStart, t.fieldStart + t.fieldCount)): return a
        return owner

    def property(self, owner, field, writing=False):
        """The property that gives (or sets) a field of a library which is not public."""
        owner = self.home(owner, field)
        key = 'property', owner, field, writing
        if key not in self._getter:
            t, m, out = self.m.types[owner[1]], self.m, None
            f = next((f for f in range(t.fieldStart, t.fieldStart + t.fieldCount) if m.string(m.fields[f].name) == field), None)
            if f is not None and self.p.type(m.fields[f].type).attrs & 0x17 not in (6, 0x16):
                at, kind = next(((r[0], r[2]) for r in self.w.layout(owner) if r[1] == field), (None, None))
                out = (self.setters if writing else self.getters)(owner[1]).get(at)
                if out:
                    x = next(x for x in m.properties[t.propertyStart:t.propertyStart + t.propertyCount] if m.string(x.name) == out)
                    s = self.signature(t.methodStart + (x.setter if writing else x.getter), owner[2])
                    if (s.params[0][0] if writing else s.returns) != kind and kind[0] != 'ptr': out = None  # it does something with the value
                static = at is None
                if static: kind = next((r[2] for r in self.w.statics(owner) if r[1] == field), None)
                if out is None and kind:  # bigger values are copied in many ways, so the name and the type have to do
                    rows = []
                    for x in m.properties[t.propertyStart:t.propertyStart + t.propertyCount] if t.propertyCount else ():
                        k = x.setter if writing else x.getter
                        if k < 0: continue
                        s = self.signature(t.methodStart + k, owner[2])
                        if s.static != static or len(s.params) != writing or (s.params[0][0] if writing else s.returns) != kind: continue
                        rows.append(m.string(x.name))
                    plain = lambda x: re.sub(r'^(?:m_|s_|_)', '', x).lower()
                    out = next((x for x in rows if plain(x) == plain(field)), None)
                    if out is None and not writing and plain(field) in ('length', 'size', 'count'): out = next((x for x in rows if x in ('Count', 'Length')), None)
                    if out is None and static and len(rows) == 1 and sum(r[2] == kind for r in self.w.statics(owner)) == 1: out = rows[0]
                    if out is None and not static and len(rows) == 1 and len(self.w.layout(owner)) == 1: out = rows[0]
            self._getter[key] = out
        return self._getter[key]

    def method(self, owner, field, writing=False):
        """The method SetX(value) or GetX() that does nothing but write or read a field."""
        key = 'method', owner, field, writing
        if key not in self._getter:
            t, m, b = self.m.types[owner[1]], self.m, self.p.bin
            row = next((r for r in self.w.layout(owner) if r[1] == field), None)
            out = None
            for i in range(t.methodStart, t.methodStart + t.methodCount) if row else ():
                x = m.methods[i]
                name = m.string(x.name)
                if not name.startswith('Set' if writing else 'Get') or x.flags & 0x17 != 6 or x.paramCount != writing: continue
                s, a = self.signature(i, owner[2]), self.p.method_address(i)
                if (s.params[0][0] if writing else s.returns) != row[2] or not a: continue
                code = b.data[b.at(a):b.at(a) + 16]
                if writing:
                    r = re.match(rb'(?:\x48\x89|\x66\x89|\x89|\x88)(?:\x51(.)|\x91(....)|(\x11))\xC3|\xF3\x0F\x11(?:\x49(.)|\x89(....)|(\x09))\xC3', code, re.S)
                    small, big = (r[1] or r[4], r[2] or r[5]) if r else (None, None)
                else:
                    r = re.match(rb'(?:\x48\x8B|\x8B|\x0F\xB6|\x0F\xB7|\xF3\x0F\x10)(?:[\x41\x49](.)|[\x81\x89](....)|([\x01\x09]))\xC3', code, re.S)
                    small, big = (r[1], r[2]) if r else (None, None)
                if r and (small[0] if small else int.from_bytes(big, 'little') if big else 0) == row[0] + self.p.header(i): out = name
            self._getter[key] = out
        return self._getter[key]

    def setters(self, owner):
        """{field offset: property} for setters that only store."""
        key = 'setters', owner
        if key not in self._getter:
            t, rows, b = self.m.types[owner], {}, self.p.bin
            for x in self.m.properties[t.propertyStart:t.propertyStart + t.propertyCount] if t.propertyCount else ():
                if x.setter < 0: continue
                index = t.methodStart + x.setter
                a = self.p.method_address(index)
                if self.m.methods[index].flags & 0x10 or self.m.methods[index].paramCount != 1 or not a: continue
                m = re.match(rb'(?:\x48\x89|\x66\x89|\x89|\x88)(?:\x51(.)|\x91(....)|(\x11))\xC3|\xF3\x0F\x11(?:\x49(.)|\x89(....)|(\x09))\xC3', b.data[b.at(a):b.at(a) + 16], re.S)
                if m:
                    small, big = m[1] or m[4], m[2] or m[5]
                    rows.setdefault((small[0] if small else int.from_bytes(big, 'little') if big else 0) - self.p.header(index), self.m.string(x.name))
            self._getter[key] = rows
        return self._getter[key]

    def getters(self, owner):
        """{field offset: property} for simple properties, read from the machine code: compilers copy such getters into their callers."""
        if owner not in self._getter:
            t, rows, b = self.m.types[owner], {}, self.p.bin
            for x in self.m.properties[t.propertyStart:t.propertyStart + t.propertyCount] if t.propertyCount else ():
                if x.getter < 0: continue
                index = t.methodStart + x.getter
                method = self.m.methods[index]
                a = self.p.method_address(index)
                if method.flags & 0x10 or method.paramCount or not a: continue
                code = b.data[b.at(a):b.at(a) + 16]
                m = re.match(rb'(?:\x48\x8B|\x8B|\x0F\xB6|\x0F\xB7|\xF3\x0F\x10|\xF2\x0F\x10|\x48\x0F\xBE|\x0F\xBE)(?:([\x41\x49])(.)|([\x81\x89])(....)|([\x01\x09]))\xC3', code, re.S)
                if m:
                    at = m[2][0] if m[1] else int.from_bytes(m[4], 'little') if m[3] else 0
                    rows.setdefault(at - self.p.header(index), self.m.string(x.name))
            self._getter[owner] = rows
        return self._getter[owner]
