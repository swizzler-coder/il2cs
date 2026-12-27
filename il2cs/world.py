"""Everything the lifter has to know about the names in Ghidra's output: C layouts, functions, globals and their C# meaning."""
import json
import os
import re
from .layout import DEFAULT
from .native import Native
from .unscramble import rename

BASIC = {'void': 1, 'bool': 1, 'char': 1, 'sbyte': 1, 'byte': 1, 'undefined': 1, 'undefined1': 1, 'uchar': 1, 'schar': 1, 'wchar16': 2, 'short': 2, 'ushort': 2,
         'undefined2': 2, 'undefined3': 3, 'int3': 3, 'uint3': 3, 'int': 4, 'uint': 4, 'float': 4, 'undefined4': 4, 'wchar32': 4, 'dword': 4, 'undefined5': 5, 'int5': 5, 'uint5': 5,
         'undefined6': 6, 'int6': 6, 'uint6': 6, 'undefined7': 7, 'int7': 7, 'uint7': 7, 'longlong': 8, 'ulonglong': 8, 'double': 8, 'undefined8': 8, 'long': 4, 'ulong': 4, 'code': 1,
         'int16': 16, 'uint16': 16, 'float10': 10, 'float16': 16, 'size_t': 8}
CPRIM = {'void': 1, 'bool': 2, 'wchar16': 3, 'sbyte': 4, 'byte': 5, 'short': 6, 'ushort': 7, 'int': 8, 'uint': 9, 'longlong': 10, 'ulonglong': 11, 'float': 12, 'double': 13, 'char': 4, 'uchar': 5}
RAW = {'undefined', 'undefined1', 'undefined2', 'undefined3', 'undefined4', 'undefined5', 'undefined6', 'undefined7', 'undefined8', 'longlong', 'ulonglong', 'int', 'uint'}

THREAD = 0x40000  # where the [ThreadStatic] fields are put behind the ordinary static ones


def retree(t):
    if t[0] == 'def': return ('def', t[1], tuple(retree(a) for a in t[2]))
    if t[0] == 'var': return tuple(t)
    return (t[0], t[1]) if t[0] == 'prim' else (t[0], retree(t[1]))


def cname(name): return name.replace('$', '_')


class Function:
    __slots__ = ('name', 'returns', 'params', 'items', 'shared', 'm', '_by', 'empty')

    def __init__(self, name, returns, params, items, meta=None):
        self.m, self._by, self.empty = meta, None, False
        self.name, self.returns, self.params, self.items, self.shared = name, returns, params, items, name.startswith('shared_')

    def __repr__(self): return self.name

    def candidates(self, receivers):
        """The methods this address can stand for when it is called on one of these types (None: unknown)."""
        if len(self.items) < 40 or receivers is None: return self.items
        if self._by is None:
            self._by = {}
            for x in self.items:
                y = self.m.methods[x[0]]
                self._by.setdefault(None if y.flags & 0x10 else y.declaring, []).append(x)
        return [x for d in [None, *receivers] for x in self._by.get(d, ())]


class World:
    def holes(self, t):
        """The bytes of a struct that belong to no field, as far as they only align the next one."""
        if t not in self.hollow:
            full, out = {o + i for o, k, *_ in self.leaves(t) for i in range(k)} if self.is_value(t) and t[0] == 'def' and self.layout(t) else set(), set()
            run = []
            for i in range(self.size(t) + 1 if full else 0):
                if i in full or i == self.size(t):
                    if len(run) < 8: out.update(run)
                    run = []
                else: run.append(i)
            self.hollow[t] = frozenset(out)
        return self.hollow[t]

    def __init__(self, program, folder):
        program.load_stubs(folder)
        self.folder, self.finals, self.imports, self.natives = folder, {}, {}, {}
        self.p, self.m, self.native = program, program.meta, Native(program)
        with open(os.path.join(folder, 'maps.json'), encoding='utf-8') as f: maps = json.load(f)
        self.types = {k: retree(v) for k, v in maps['types'].items()}
        for k, t in self.types.items():  # the C text knows the types by the names they got in the export
            self.native.names.setdefault(t, k)
            self.native.taken.setdefault(k.lower(), t)
        self.builtin = self.native.builtin()
        self.gaps, self.hollow, self.reached, self.lenient = {}, {}, {}, None  # a list there collects problems instead of stopping at the first
        self.exact, self.constructors, self.chosen, self.checking = {}, None, set(), False
        self.runtime = program._layout = {**DEFAULT, **{c[0]: int(c[1], 16) for c in self.rows(folder, 'layout.tsv')}} if os.path.exists(os.path.join(folder, 'layout.tsv')) else program.layout
        self.vtable = self.runtime['vtable']
        self.globals = {cname(k): v for k, v in maps['globals'].items()}
        self.catches = {}  # number of a catch block, as the decompile step counts them: type of the exception
        for c in self.rows(folder, 'catches.tsv'):
            if c[2] and c[3]: self.catches[len(self.catches) + 1] = c[3].split(';')[0]
        self.global_type, self.functions, self.helpers, self.structs, self.arrays, self.enums, self.enum_value = {}, {}, {}, {}, {}, {}, {}
        self.unsigned_enums = set()  # the C code compares an enum without negative values as an unsigned number, unless it says (int)
        for c in self.rows(folder, 'globals.tsv'): self.global_type[cname(c[1])] = c[2]
        for c in self.rows(folder, 'functions.tsv'):
            items = [(i, tuple(map(retree, cls)), tuple(map(retree, own))) for i, cls, own in maps['functions'][c[2]]]
            self.functions[cname(c[2])] = Function(c[2], c[3], [x.split(' ', 1)[0].lstrip('=') for x in c[4:] if x], items, self.m)
            if c[2].startswith('shared_'):  # many empty methods share one function that only returns
                at = program.bin.at(int(c[2][7:], 16))
                if at is not None: self.functions[cname(c[2])].empty = program.bin.data[at:at + 3] == b'\xc2\0\0' or program.bin.data[at:at + 1] == b'\xc3'
        self.renamed = {}  # helpers that were recognised only after the C text was written
        for c in self.rows(folder, 'helpers.tsv'): self.helpers['il2cpp_' + c[1]], self.renamed['sub_' + c[0]] = c[2] or 'undefined8', 'il2cpp_' + c[1]; self.renamed['runtime_' + c[0]] = 'il2cpp_' + c[1]
        for c in self.rows(folder, 'types.tsv'):
            if c[0] == 'E':
                self.enums[c[1]] = int(c[2])
                for x in c[3:]:
                    k, _, v = x.rpartition('=')
                    if k: self.enum_value.setdefault(c[1] + '_' + k, (c[1], int(v)))
                if not any(x.rpartition('=')[2].startswith('-') for x in c[3:]): self.unsigned_enums.add(c[1])
            elif c[0] in 'ST':
                fields = {} if c[0] == 'T' or c[3] == '1' else {'klass': (0, c[1] + '_c*'), 'monitor': (8, 'void*')}
                for x in c[4 if c[0] == 'S' else 3:]:
                    f = x.split(' ', 2)
                    if len(f) == 3: fields[f[2]] = (int(f[0]), 'code*' if f[1].startswith('fn:') else f[1].lstrip('='))
                self.structs[c[1] + ('_s' if c[0] == 'T' else '')] = (int(c[2]), fields)
            elif c[0] == 'V':
                fields = {'static_fields': (0xB8, c[1] + '_s*'), 'cctor_finished': (self.runtime['finished'], 'int')}
                for i, x in enumerate(c[3:]): fields['vt' + x.split('|')[0]] = (int(c[2]) + 16 * i, 'VirtualInvokeData')
                self.structs[c[1] + '_c'] = (int(c[2]) + 16 * len(c[3:]), fields)
            elif c[0] == 'A':
                self.arrays[c[1]] = (c[2].lstrip('='), int(c[3]))
                self.structs[c[1]] = (0x20, {'klass': (0, 'Il2CppClass*'), 'monitor': (8, 'void*'), 'bounds': (16, 'void*'), 'max_length': (24, 'ulonglong'), 'm_Items': (0x20, c[2].lstrip('=') + '[]')})
        self.structs.update({'Il2CppClass': (self.vtable, {}), 'Il2CppType': (16, {}), 'Object': (16, {'klass': (0, 'Il2CppClass*'), 'monitor': (8, 'void*')}),
                             'MethodInfo': (0x58, {'methodPointer': (0, 'void*'), 'klass': (0x20, 'Il2CppClass*'), 'rgctx_data': (0x38, 'void**')}),
                             'VirtualInvokeData': (16, {'methodPtr': (0, 'void*'), 'method': (8, 'MethodInfo*')}),
                             'System_String': (0x18, {'klass': (0, 'Il2CppClass*'), 'monitor': (8, 'void*'), '_stringLength': (16, 'int'), '_firstChar': (20, 'wchar16')})})
        self.names = set(self.structs) | set(self.enums)
        self._size, self._layout, self._parents = {}, {}, {}
        self.by_name = {}
        for i in range(len(self.m.types)):
            if self.m.types[i].declaring < 0: self.by_name.setdefault((self.m.string(self.m.types[i].ns) + '.' + self.p.simple_name(i)).lstrip('.') + '`%d' % len(self.p.generic_names(self.m.types[i].container)), i)
        self.unity_object = self.by_name.get('UnityEngine.Object`0')
        self.delegate = self.by_name.get('System.MulticastDelegate`0')
        rename(self)

    def rows(self, folder, name):
        with open(os.path.join(folder, name), encoding='utf-8') as f:
            for line in f: yield line.rstrip('\n').split('\t')

    # ---- C side ---------------------------------------------------------------------------------
    def csize(self, c):
        if c.endswith('*'): return 8
        m = re.match(r'(\w+)((?:\[\w+\])+)$', c)
        if m:
            n = self.csize(m[1])
            for k in re.findall(r'\[(\w+)\]', m[2]): n *= int(k, 0)
            return n
        if c in BASIC: return BASIC[c]
        if c in self.enums: return self.enums[c]
        if c in self.structs: return self.structs[c][0]
        return 8

    def tree(self, c):
        """C# type for a C type; None when C says nothing useful."""
        if c.endswith('*'):
            inner = c[:-1]
            if inner in ('System_String',): return ('prim', 14)
            if inner == 'Object': return ('prim', 28)
            if inner in self.types:
                t = self.types[inner]
                return ('ptr', t) if self.is_value(t) else t
            if inner in CPRIM and inner != 'void': return ('ptr', ('prim', CPRIM[inner]))
            if inner.endswith('*'):
                t = self.tree(inner)
                return ('ptr', t) if t else None
            return None
        if c in self.types: return self.types[c]
        if c in CPRIM and c not in ('longlong', 'ulonglong', 'char', 'uchar'): return ('prim', CPRIM[c])
        return None

    def is_struct(self, c): return c in self.structs and c in self.types and self.is_value(self.types[c])

    # ---- C# side --------------------------------------------------------------------------------
    def definition(self, t): return self.m.types[t[1]] if t and t[0] == 'def' else None

    def is_enum(self, t): return bool(t and t[0] == 'def' and self.m.types[t[1]].bits & 2)

    def is_value(self, t):
        if not t: return False
        if t[0] == 'prim': return t[1] not in (14, 28, 1)
        return t[0] == 'ptr' or t[0] == 'def' and bool(self.m.types[t[1]].bits & 1)

    def is_reference(self, t): return bool(t) and not self.is_value(t)

    def primitive(self, t):
        """The primitive kind behind enums and System.Int32-like definitions, else None."""
        if not t: return None
        if t[0] == 'prim': return t[1]
        if t[0] == 'def':
            d = self.m.types[t[1]]
            if d.bits & 2: return self.p.type(d.element).kind
            c = self.native.ctype(t).lstrip('=')
            if c in CPRIM and c != 'void': return CPRIM[c]
            if c == 'System_String*': return 14
            if c == 'Object*': return 28
        return None

    def plain(self, t):
        """System.Int32 and friends as primitives; enums stay themselves."""
        if t and t[0] == 'def' and not self.m.types[t[1]].bits & 2:
            k = self.primitive(t)
            if k: return ('prim', k)
        return t

    def size(self, t):
        if t not in self._size: self._size[t] = self.native.size_align(t)[0]
        return self._size[t]

    def layout(self, t):
        """[(offset, field name, type, field index)]. A field that a class further down hides behind one of the same name is called name^class."""
        if t not in self._layout:
            rows = [(o, n, self.plain(b), f) for o, n, b, f in self.native.layout(t)[2]] if t[0] == 'def' and not self.is_enum(t) and not self.primitive(t) else []
            last = {n: k for k, (_, n, _, _) in enumerate(rows)}
            if len(last) < len(rows): rows = [(o, n if last[n] == k else '%s^%d' % (n, self.holder(t, f)), b, f) for k, (o, n, b, f) in enumerate(rows)]
            self._layout[t] = rows
        return self._layout[t]

    def holder(self, t, field):
        """The class that declares a field."""
        return next((a[1] for a in self.ancestry(t) if a[0] == 'def' and 0 <= field - self.m.types[a[1]].fieldStart < self.m.types[a[1]].fieldCount), t[1])

    def statics(self, t):
        key = ('static', t)
        if key not in self._layout: self._layout[key] = [(o, n, self.plain(b), None) for o, n, b in self.native.statics(t)[1] + [(THREAD + o, n, b) for o, n, b in self.native.thread_statics(t)]]
        return self._layout[key]

    def fixed(self, t):
        """The bytes of the static fields that get their value once and for all."""
        key = ('fixed', t)
        if key not in self._layout:
            d, names = self.m.types[t[1]] if t[0] == 'def' else None, set()
            if d is not None and d.fieldCount: names = {self.m.string(f.name) for f in self.m.fields[d.fieldStart:d.fieldStart + d.fieldCount] if self.p.type(f.type).attrs & 0x30 == 0x30}
            self._layout[key] = frozenset(o + i for o, n, ft, _ in self.statics(t) if n in names for i in range(self.size(ft) if self.is_value(ft) else 8))
        return self._layout[key]

    def leaves(self, t, base=0):
        """[(offset, size, type, path)] of a value type, down to primitives."""
        rows = self.layout(t) if self.is_value(t) else []
        if not rows: return [(base, self.size(t), t, ())]
        out = []
        for o, n, ft, _ in rows:
            for a, s, lt, path in self.leaves(ft, base + o): out.append((a, s, lt, ((n, t),) + path))
        return out

    def descend(self, t, offset, size, rows=None):
        """(path, type) of the field of 'size' bytes at an offset; type None when it covers several fields."""
        path = ()
        while True:
            if rows is None:
                if offset == 0 and size >= self.size(t): return (path, t) if size == self.size(t) or not self.layout(t) else (path, None)
                rows = self.layout(t) if t[0] == 'def' else []
                if not rows: return (path, t) if offset == 0 and self.size(t) <= 8 else None
            hit = None
            for o, n, ft, _ in rows:
                s = self.size(ft)
                if o <= offset < o + s: hit = (o, n, ft, s)
            if hit is None: return None
            o, n, ft, s = hit
            if offset - o + size > s: return (path, None)
            path += ((n, t),)
            offset, t, rows = offset - o, ft, None

    def variables(self, container):
        """The type parameters of a generic type or method."""
        if container < 0: return ()
        c = self.m.genericContainers[container]
        return tuple(('var', re.sub(r'\W', '_', self.m.string(self.m.genericParams[i].name)), i) for i in range(c.start, c.start + c.count))

    def constraints(self, t):
        """Types a type parameter has to derive from."""
        g = self.m.genericParams[t[2]]
        c = self.m.genericContainers[g.owner]
        mine = self.variables(g.owner)
        cls, own = (mine, ()) if not c.isMethod else (self.variables(self.m.types[self.m.methods[c.owner].declaring].container), mine)
        return [self.plain(self.native.bind(self.p.type(self.m.genericConstraints[k]), cls, own)) for k in range(g.constraintStart, g.constraintStart + g.constraintCount)]

    def generic_name(self, item, kind, n):
        """Name of the n-th entry that shared code reads from its method's ('m') or class's ('c') run-time table."""
        index, cls, own = item
        x = self.m.methods[index]
        image = self.p.type_image[x.declaring]
        rows = self.p.generic_data(image, x.token if kind == 'm' else self.m.types[x.declaring].token)
        if not 0 <= n < len(rows): return None
        what, i = rows[n]
        name = 'Generic_%d_%x_%s%d_%s' % (index, hash((cls, own)) & 0xFFFFFF, kind, n, {1: 'Type', 2: 'TypeInfo', 3: 'Method'}.get(what))
        if name not in self.globals:
            bind = lambda t: self.native.bind(t._replace(byref=False), cls, own)
            if what in (1, 2):
                b = bind(self.p.type(i))
                self.globals[name], self.global_type[name] = (('type' if what == 2 else 'typeref'), b), 'Il2CppClass*' if what == 2 else 'Il2CppType*'
            elif what == 3:
                method, c, o = self.p.spec(i)
                self.globals[name], self.global_type[name] = ('methodspec', (method, tuple(map(bind, c)), tuple(map(bind, o)))), 'MethodInfo*'
            else: return None
        return name

    def number(self, t):
        """The number of the type definition behind a type; ints and so on have one too."""
        if t[0] == 'def': return t[1]
        name = {2: 'Boolean', 3: 'Char', 4: 'SByte', 5: 'Byte', 6: 'Int16', 7: 'UInt16', 8: 'Int32', 9: 'UInt32', 10: 'Int64', 11: 'UInt64', 12: 'Single', 13: 'Double', 14: 'String', 24: 'IntPtr', 25: 'UIntPtr', 28: 'Object'}.get(t[1]) if t[0] == 'prim' else None
        return self.by_name.get('System.%s`0' % name) if name else None

    def sees(self, a, b):
        """Can the code of class a use class b, going by the libraries its assembly refers to?"""
        a, b = self.p.type_image[a], self.p.type_image[b]
        if a not in self.reached:
            m, todo, seen = self.m, [self.m.images[a].assembly], set()
            while todo:
                x = todo.pop()
                if x in seen: continue
                seen.add(x)
                todo += m.referencedAssemblies[m.assemblies[x].refStart:m.assemblies[x].refStart + m.assemblies[x].refCount]
            self.reached[a] = {m.assemblies[x].image for x in seen}
        return b in self.reached[a]

    def foreign(self, index):
        """Does this class belong to a library, not to the code that is being written?"""
        return bool(self.chosen) and self.p.type_image[index] not in self.chosen

    def parent(self, t):
        if t not in self._parents:
            r = None
            if t and t[0] == 'var': r = next((c for c in self.constraints(t) if c[0] == 'var' or not self.definition(c) or not self.definition(c).flags & 0x20), ('prim', 28))
            if t and t[0] == 'def':
                d = self.m.types[t[1]]
                if d.parent >= 0: r = self.plain(self.native.bind(self.p.type(d.parent), t[2], ()))
            elif t and t[0] in ('array', 'marray') or t == ('prim', 14): r = ('prim', 28)
            self._parents[t] = r
        return self._parents[t]

    def ancestry(self, t):
        out = []
        while t and t not in out: out.append(t); t = self.parent(t)
        if out and out[-1] != ('prim', 28): out.append(('prim', 28))
        return out

    def interfaces(self, t):
        seen, queue = set(), [x for x in self.ancestry(t) if x[0] == 'def']
        for x in self.ancestry(t):
            if x[0] == 'var':
                more = [c for c in self.constraints(x) if c[0] == 'def' and self.definition(c).flags & 0x20]
                seen.update(more); queue += more
        while queue:
            x = queue.pop()
            d = self.m.types[x[1]]
            for k in range(d.interfaceCount):
                i = self.native.bind(self.p.type(self.m.interfaces[d.interfaceStart + k]), x[2], ())
                if i not in seen: seen.add(i); queue.append(i)
        return seen

    def derives(self, t, base):
        if t == base or base == ('prim', 28): return True
        if not t or not base: return False
        if base[0] == 'def' and self.m.types[base[1]].flags & 0x20: return base in self.interfaces(t) or t[0] == 'array'
        return base in self.ancestry(t)

    def possible(self, have, want):
        """Can an object known as one type be of the other type as well? Otherwise a cast between them always throws."""
        if not have or not want or have[0] in ('ptr', 'statics', 'class') or want[0] in ('ptr', 'statics', 'class'): return True
        if self.derives(have, want) or self.derives(want, have): return self.is_reference(have) or not have[0] == 'def' or self.derives(have, want)
        if have[0] == 'var' or want[0] == 'var' or self.nameless(have) == self.nameless(want): return True
        if have[0] in ('array', 'marray') and want[0] == 'def' and self.p.full_name(want[1]) == 'System.Array': return True
        if have[0] == want[0] == 'array': return self.is_reference(have[1]) and self.is_reference(want[1]) and 'var' not in (have[1][0], want[1][0]) and self.possible(have[1], want[1])
        a, b = (bool(x[0] == 'def' and self.m.types[x[1]].flags & 0x20) for x in (have, want))
        rows = [x for x in ([have] if a else self.interfaces(have)) if x[0] == want[0] == 'def' and x[1] == want[1]] if b else []
        if rows: return any(all(self.nameless(p) == self.nameless(q) or self.varies(p, q, v) for v, p, q in zip(self.variables(self.m.types[x[1]].container), x[2], want[2])) for x in rows)
        if a and b: return True
        if b: return not (self.is_value(have) or have[0] in ('prim', 'array') or have[0] == 'def' and self.m.types[have[1]].flags & 0x100)
        if a: return not (self.is_value(want) or want[0] == 'def' and self.m.types[want[1]].flags & 0x100)
        return False

    def varies(self, p, q, v):
        """May an interface with one type argument stand for the same interface with the other?"""
        mode = self.m.genericParams[v[2]].flags & 3
        if mode == 2: p, q = q, p
        return bool(mode) and self.is_reference(p) and self.is_reference(q) and (self.derives(p, q) or p[0] != 'var' != q[0] and self.possible(p, q))

    def same(self, a, b): return self.nameless(a) == self.nameless(b)

    def nameless(self, t):
        """A nested class repeats the type parameters of the class around it: the same name means the same type."""
        if t[0] == 'var': return t[:2]
        return (t[0], self.nameless(t[1])) if t[0] in ('array', 'marray', 'ptr') else (t[0], t[1], tuple(map(self.nameless, t[2]))) if t[0] == 'def' else t

    def is_unity(self, t): return bool(t and t[0] == 'def' and any(x[0] == 'def' and x[1] == self.unity_object for x in self.ancestry(t)))

    def is_delegate(self, t): return bool(t and t[0] == 'def' and any(x[0] == 'def' and x[1] == self.delegate for x in self.ancestry(t)[1:]))

    def common(self, a, b):
        if self.derives(a, b): return b
        if self.derives(b, a): return a
        up = self.ancestry(b)
        return next((x for x in self.ancestry(a) if x in up), ('prim', 28))
