"""Runs the compiled C# next to the decompiled original (see verify.py), so that mistakes in the written text show up as well."""
import math
import re
from .ecma import Assembly
from .lift import Failure
from .lower import N
from .tidy import VECTORS
from .verify import (FRAME, HEAP, KLASS, NOTHING, OWN, SIZE, TAG, CODE, STEP, Data, Differs, Machine, Run, Stop, Thrown, decode, encode, mask, original, signed, special)

FAULTS = {'System.' + k: (k, *more) for k, *more in (('NullReferenceException', 'null'), ('IndexOutOfRangeException', 'index', 'range'), ('InvalidCastException', 'badcast'), ('DivideByZeroException', 'division'),
                                                     ('ArrayTypeMismatchException',), ('OverflowException',))}
OBJECT, VOID, FLOAT = ('prim', 28), ('prim', 1), ('prim', 12)
SMALL = {'b': 'i4', 'i1': 'i4', 'u1': 'i4', 'i2': 'i4', 'u2': 'i4', 'u4': 'i4', 'u8': 'i8'}
ELEMENT = {'i1': 'i1', 'u1': 'u1', 'i2': 'i2', 'u2': 'u2', 'i4': 'i4', 'u4': 'u4', 'i8': 'i8', 'i': 'i8', 'r4': 'f4', 'r8': 'f8', 'ref': 'p'}
CONVERT = {'i1': 'i1', 'u1': 'u1', 'i2': 'i2', 'u2': 'u2', 'i4': 'i4', 'u4': 'u4', 'i8': 'i8', 'u8': 'u8', 'i': 'i8', 'u': 'u8', 'r4': 'f4', 'r8': 'f8'}


class Fixed(int):
    """A number that stands in the code itself."""


def simple(name):
    """A type or member name without what C# cannot spell."""
    name = re.sub(r'\W', '_', name.split('`')[0])
    return '_' + name if name[:1].isdigit() else name


class Library:
    """Connects names in compiled files with the types and methods of the game."""
    def __init__(self, world, names, paths):
        self.w, self.names, self.files = world, names, {p: Assembly(p) for p in paths}
        m, p, self.known = world.m, world.p, {}
        for i in range(len(m.types)):
            chain, k = [], i
            while k is not None: chain.append(k); k = p.outer(k)
            chain.reverse()
            total, parts = 0, []
            for k in chain:
                n = len(p.generic_names(m.types[k].container))
                parts.append((simple(m.string(m.types[k].name)), n - total)); total = max(n, total)
            self.known.setdefault((m.string(m.types[chain[0]].ns), tuple(parts)), []).append(i)
        self.definitions, self._methods, self._empty = {}, {}, None
        for a in self.files.values():
            for row in range(len(a.tables[2])):
                i = self.index(a.type_name(2, row), None)
                if i is not None: self.definitions.setdefault(i, (a, row))

    def index(self, name, near):
        """The number of a type that is given by its name."""
        _, ns, parts = name
        rows = self.known.get((ns, tuple((simple(x), int(x.split('`')[1]) if '`' in x else 0) for x in parts)))
        if not rows: return None
        if len(rows) > 1 and near is not None:
            image = self.w.p.type_image[near]
            rows = [i for i in rows if self.w.p.type_image[i] == image] or [i for i in rows if self.w.sees(near, i)] or rows
        return rows[0]

    def tree(self, t, cls, own, near):
        k = t[0]
        if k == 'prim': return t
        if k == '!': return cls[t[1]]
        if k == '!!': return own[t[1]]
        if k in ('ptr', 'byref', 'array', 'marray'): return ('ptr' if k == 'byref' else k, self.tree(t[1], cls, own, near))
        args = ()
        if k == 'inst': t, args = t[1], tuple(self.tree(a, cls, own, near) for a in t[2])
        i = self.index(t, near)
        if i is None: raise Stop('type %s' % '.'.join(t[2]))
        if not args:
            n = len(self.w.p.generic_names(self.w.m.types[i].container))
            if n: args = tuple(cls[:n]) if len(cls) >= n else (OBJECT,) * n
        return self.w.plain(('def', i, args))

    def methods(self, i):
        """{name: numbers of the methods}"""
        if i not in self._methods:
            t, rows = self.w.m.types[i], {}
            for k in range(t.methodStart, t.methodStart + t.methodCount) if t.methodCount else ():
                name = self.w.m.string(self.w.m.methods[k].name)
                rows.setdefault(name if name in ('.ctor', '.cctor') else simple(name), []).append(k)
            self._methods[i] = rows
        return self._methods[i]

    def find(self, file, token, cls, own, near):
        """The signature of the method that an instruction names, or (type, name, types) when the game has no such method."""
        t, name, _, _, sig, args = file.method(token)
        owner = self.tree(t, cls, own, near)
        args = tuple(self.tree(a, cls, own, near) for a in args)
        if owner[0] in ('array', 'marray'): return owner, name, sig
        i = self.w.number(owner)
        if i is None: return owner, name, sig
        rows = self.methods(i).get(name if name in ('.ctor', '.cctor') else simple(name), ())
        rows = [k for k in rows if self.w.m.methods[k].paramCount == len(sig) - 1]
        given = owner[2] if owner[0] == 'def' else ()
        if len(rows) > 1:
            want = [self.tree(x, given, args or (OBJECT,) * 9, near) for x in sig]
            exact = []
            for k in rows:
                s = self.names.signature(k, given, args)
                if len(self.w.p.generic_names(self.w.m.methods[k].container)) == len(args) and [s.returns if not s.ref else ('ptr', s.returns), *(p[0] for p in s.params)] == want: exact.append(k)
            rows = exact or [k for k in rows if [p[0] for p in self.names.signature(k, given, args).params] == want[1:]] or rows
        if not rows: return owner, name, sig
        return self.names.signature(rows[0], given, args)

    def compiled(self, index):
        """(file, row) of the compiled form of a method."""
        x = self.w.m.methods[index]
        if x.declaring not in self.definitions: return None
        a, row = self.definitions[x.declaring]
        name = self.w.m.string(x.name)
        name = name if name in ('.ctor', '.cctor') else simple(name)
        cls, own = self.w.variables(self.w.m.types[x.declaring].container), self.w.variables(x.container)
        s, rows = self.names.signature(index, cls, own), []
        for r in a.methods(row):
            have = a.string(a.tables[6][r][3])
            if (have if have in ('.ctor', '.cctor') else simple(have)) != name: continue
            _, generic, sig, _ = a.method_signature(a.blob(a.tables[6][r][4]))
            if generic != len(own) or len(sig) - 1 != len(s.params): continue
            rows.append((r, sig))
        if len(rows) > 1: rows = [(r, sig) for r, sig in rows if [self.tree(t, cls, own, x.declaring) for t in sig[1:]] == [p[0] for p in s.params]]
        return (a, rows[0][0]) if rows else None

    def empty(self, index):
        """Does this method do nothing?"""
        if self._empty is None: self._empty = {i[0] for f in self.w.functions.values() if f.empty for i in f.items}
        return index in self._empty


class Compiled(Machine):
    """Executes the instructions of one method."""
    def __init__(self, library, run, lift, item, error):
        super().__init__(library.w, run, lift, lift.low)
        self.library, self.item, self.error, self.near = library, item, error, library.w.m.methods[item[0]].declaring
        self.sig, self.depth, self.inside_first = lift.sig, 0, False

    def kind(self, n):
        if n.k == 'kept': return n.v[1]
        if n.k == 'raw': return 'p'
        return super().kind(n)

    def tree_of(self, t): return self.library.tree(t, self.item[1], self.item[2], self.near)

    def type_of(self, token): return self.tree_of(self.file.type(token >> 24, (token & 0xFFFFFF) - 1))

    def execute(self, file, row, given):
        """given: the values of the arguments, this first."""
        self.file = file
        w, run = self.w, self.run
        body = file.body(row)
        if body is None: raise Stop('no instructions')
        local, code, clauses = body
        s, args = self.sig, []
        types = ([('ptr', s.owner) if w.is_value(s.owner) else s.owner] if not s.static else []) + [p[0] for p in s.params]
        for t, v in zip(types, given):
            a, k = run.room(), self.kind_of(t)
            if len(v) == 3: a = v[0]  # a struct that stays where the caller has put it
            else: run.write(a, self.width(k), v)
            args.append((a, k))
        rows = []
        for t in local:
            a, k = run.room(), self.kind_of(self.tree_of(t))
            run.write(a, self.width(k), NOTHING)
            rows.append((a, k))
        self.arguments, self.locals, self.stack = args, rows, []
        pc, pending, caught = 0, [], []
        while True:
            run.left -= 1
            if run.left < -60000: raise Stop('enough')
            op, x, after = code[pc]
            try:
                r = self.step(op, x, after, caught)
                if r is None: pc = after; continue
                if r[0] == 'return': return r[1]
                if r[0] == 'go': pc = r[1]; continue
                if r[0] == 'leave':
                    self.stack = []
                    todo = [c[3] for c in clauses if c[0] == 2 and c[1] <= pc < c[2] and not c[1] <= r[1] < c[2]]
                    pending.append(('go', todo, r[1]))
                elif r[0] != 'end': raise Stop('instruction ' + op)
                way, todo, target = pending[-1]
                if todo: pc = todo.pop(0); self.stack = []; continue
                pending.pop()
                if way == 'go': pc = target; continue
                raise target
            except Thrown as e:
                todo, handler = [], None
                for c in clauses:
                    if not c[1] <= pc < c[2]: continue
                    if c[0] == 2 or c[0] == 4: todo.append(c[3])
                    elif c[0] == 0: handler = c; break
                    else: raise Stop('exception filter')
                if handler is None and not todo: raise
                value = e.args[1] if len(e.args) > 1 and e.args[1] else run.data.exception()
                if handler: caught.append(value)
                if todo:
                    pending.append(('go', todo[1:], handler[3]) if handler else ('throw', todo[1:], e))
                    pc, self.stack = todo[0], []
                    if handler: self.held = value
                else: pc = handler[3]
                self.stack = [((value, 0), 'p')]

    # ---- the stack ------------------------------------------------------------------------------
    def push(self, value, kind):
        if isinstance(kind, str) and kind in SMALL:
            value, kind = self.convert(value, kind, SMALL[kind]), SMALL[kind]
        self.stack.append((value, kind))

    def pop(self, want=None):
        if not self.stack: raise Stop('empty stack')
        value, kind = self.stack.pop()
        if want is None: return value, kind
        return self.convert(value, kind, want)

    def place(self):
        """An address from the stack."""
        v, _ = self.pop()
        if v[1] & mask(8): raise Stop('address from nowhere')
        return v[0]

    def used_at(self, a):
        if a < 0x10000: raise Thrown('null')
        return a

    def fetch(self, a, kind):
        self.used_at(a)
        self.push(self.run.read(a, self.width(kind), kind), kind)

    def put(self, a, kind, value):
        self.used_at(a)
        self.run.write(a, self.width(kind), value, kind)

    def step(self, op, x, after, caught):
        run, w = self.run, self.w
        if op in ('nop', 'readonly.', 'volatile.', 'unaligned.', 'tail.'): return
        if op == 'ldloc' or op == 'ldarg':
            a, k = (self.locals if op == 'ldloc' else self.arguments)[x]
            return self.push(run.read(a, self.width(k), k), k)
        if op == 'stloc' or op == 'starg':
            a, k = (self.locals if op == 'stloc' else self.arguments)[x]
            return run.write(a, self.width(k), self.pop(k))
        if op == 'ldloca' or op == 'ldarga': return self.push(((self.locals if op == 'ldloca' else self.arguments)[x][0], 0), 'p')
        if op == 'ldnull': return self.push(NOTHING, 'p')
        if op == 'ldc.i4': return self.push((Fixed(x & mask(4)), 0), 'i4')
        if op == 'ldc.i8': return self.push((x & mask(8), 0), 'i8')
        if op == 'ldc.r4': return self.push((x, 0), 'f4')
        if op == 'ldc.r8': return self.push((x, 0), 'f8')
        if op == 'dup': self.stack.append(self.stack[-1]); return
        if op == 'pop': self.pop(); return
        if op == 'ret':
            if self.sig.returns == VOID and not self.sig.ref: return 'return', None
            k = 'p' if self.sig.ref else self.kind_of(self.sig.returns)
            return 'return', (self.pop(k), self.width(k))
        if op == 'br': return 'go', x
        if op in ('brfalse', 'brtrue'):
            v, k = self.pop()
            if v[1] & mask(self.width(k)): raise Stop('decision from nowhere')
            return ('go', x) if bool(v[0] & mask(self.width(k))) == (op == 'brtrue') else None
        if op in ('beq', 'bge', 'bgt', 'ble', 'blt', 'bne.un', 'bge.un', 'bgt.un', 'ble.un', 'blt.un'):
            r = self.test(op[1:3], op.endswith('.un') and op != 'bne.un')
            if r[1]: raise Stop('decision from nowhere')
            return ('go', x) if r[0] else None
        if op in ('ceq', 'cgt', 'clt', 'cgt.un', 'clt.un'): return self.push(self.test(op[1:3], op.endswith('.un')), 'i4')
        if op == 'switch':
            v, _ = self.pop()
            if v[1] & mask(4): raise Stop('decision from nowhere')
            return ('go', x[v[0] & mask(4)]) if v[0] & mask(4) < len(x) else None
        if op in ('add', 'sub', 'mul', 'div', 'rem', 'and', 'or', 'xor', 'div.un', 'rem.un', 'add.ovf', 'sub.ovf', 'mul.ovf', 'add.ovf.un', 'sub.ovf.un', 'mul.ovf.un'): return self.arithmetic(op)
        if op in ('shl', 'shr', 'shr.un'):
            by, _ = self.pop()
            v, k = self.pop()
            if (v[1] | by[1]) & mask(SIZE[k]): return self.push((0, mask(SIZE[k])), k)
            by = by[0] & (63 if SIZE[k] == 8 else 31)
            y = v[0] & mask(SIZE[k]) if op == 'shr.un' else decode(v[0], k)
            return self.push((encode(y << by if op == 'shl' else y >> by, k), 0), k)
        if op in ('neg', 'not'):
            v, k = self.pop()
            if v[1] & mask(SIZE[k]): return self.push((0, mask(SIZE[k])), k)
            y = decode(v[0], k)
            return self.push((encode(-y if op == 'neg' else ~y, k), 0), k)
        if op.startswith('conv.'):
            v, k = self.pop()
            if op == 'conv.r.un': return self.push(self.conversion(v, 'u' + str(SIZE[k]), 'f8'), 'f8')
            to = CONVERT[op.split('.')[-2 if op.endswith('.un') else -1]]
            if k == 'p': k = 'u8'
            if to in ('u8', 'i8') and k == 'i4' and (to == 'u8' or op.endswith('.un')): k = 'u4'
            if k in ('f4', 'f8') and to[0] != 'f':
                if to in ('u1', 'u2', 'i1', 'i2'): return self.push(self.conversion(self.conversion(v, k, 'i4'), 'i4', to), to)
                return self.push(self.conversion(v, k, to), to)
            return self.push(self.conversion(v, k, to), to)
        if op in ('ldfld', 'ldflda', 'stfld', 'ldsfld', 'ldsflda', 'stsfld'): return self.field(op, x)
        if op == 'initobj': k = self.kind_of(self.type_of(x)); return self.put(self.place(), k, NOTHING)
        if op == 'ldobj': k = self.kind_of(self.type_of(x)); return self.fetch(self.place(), k)
        if op == 'stobj':
            k = self.kind_of(self.type_of(x))
            v = self.pop(k)
            return self.put(self.place(), k, v)
        if op == 'cpobj':
            k = self.kind_of(self.type_of(x))
            a = self.place()
            return self.put(self.place(), k, run.read(self.used_at(a), self.width(k), k))
        if op.startswith('ldind.'): return self.fetch(self.place(), ELEMENT[op[6:]])
        if op.startswith('stind.'):
            v = self.pop(ELEMENT[op[6:]])
            return self.put(self.place(), ELEMENT[op[6:]], v)
        if op == 'ldlen':
            a = self.used_at(self.place())
            r = run.read(a + 0x18, 8, 'u8')
            if HEAP <= a < FRAME and not r[1]: run.data.length.setdefault(a, r[0])
            return self.push((r[0] & mask(4), 0), 'i4')
        if op.startswith(('ldelem', 'stelem')): return self.element(op, x)
        if op == 'ldstr': return self.push((run.data.tag(('text', self.file.user(x & 0xFFFFFF))), 0), 'p')
        if op == 'newarr':
            size, t = self.pop('i4'), ('array', self.type_of(x))
            return self.push(self.value(N('newarr', [N('kept', [], (size, 'i4'))], t)), 'p')
        if op in ('box', 'unbox', 'unbox.any', 'castclass', 'isinst'): return self.cast(op, self.type_of(x))
        if op == 'ldtoken':
            if x >> 24 in (1, 2, 0x1B): return self.push((run.data.tag(('class', self.type_of(x))) + 0x20, 0), 'p')
            if x >> 24 == 4: self.stack.append(((x, 0), 'token')); return
            raise Stop('token')
        if op in ('ldftn', 'ldvirtftn'):
            s = self.library.find(self.file, x, self.item[1], self.item[2], self.near)
            if isinstance(s, tuple): raise Stop('unknown method')
            if op == 'ldvirtftn': self.used_at(self.place())
            return self.push((self.entry(s, op == 'ldvirtftn'), 0), 'p')
        if op == 'sizeof': return self.push((w.size(self.type_of(x)), 0), 'i4')
        if op == 'constrained.': self.bound = self.type_of(x); return
        if op in ('call', 'callvirt'): return self.invoke(op, x)
        if op == 'newobj': return self.create(x)
        if op == 'throw':
            v, _ = self.pop()
            raise Thrown('exception', v[0]) if v[0] else Thrown('null')
        if op == 'rethrow': raise Thrown('rethrow', caught[-1] if caught else 0)
        if op == 'leave': return 'leave', x
        if op == 'endfinally': return 'end',
        raise Stop('instruction ' + op)

    def entry(self, s, virtual):
        """The value that stands for a method, the one of the original where it has the same method."""
        tags, m = self.run.data.tags, self.w.m
        key = 'method', (s.index, tuple(s.cls), tuple(s.own))
        if key in tags: return tags[key]
        for k, v in tags.items():
            if k[0] != 'method' or not isinstance(k[1], tuple): continue
            if k[1][0] == s.index: return v
            if virtual and m.methods[k[1][0]].flags & 0x40 and m.methods[k[1][0]].slot == m.methods[s.index].slot and simple(m.string(m.methods[k[1][0]].name)) == simple(s.name): return v
        return self.run.data.tag(key)

    def test(self, op, other):
        (b, kb), (a, ka) = self.pop(), self.pop()
        if not isinstance(ka, str) or not isinstance(kb, str): raise Stop('comparison of structs')
        k = 'f8' if 'f8' in (ka, kb) else 'f4' if 'f4' in (ka, kb) else 'p' if 'p' in (ka, kb) else ka if SIZE[ka] >= SIZE[kb] else kb
        a, b = self.convert(a, ka, k), self.convert(b, kb, k)
        if (a[1] | b[1]) & mask(SIZE[k]): return 0, 1
        if k == 'p' and op in ('eq', 'ne'):
            r = self.binary(N('bin', [N('kept', [], (a, 'u8')), N('kept', [], (b, 'u8'))], '=='), 'u8') if False else (int(a[0] == b[0]), 0)
            return (r[0], 0) if op == 'eq' else (1 - r[0], 0)
        if k[0] != 'f' and other or k == 'p': k = 'u' + str(SIZE[k])
        x, y = decode(a[0], k), decode(b[0], k)
        if x != x or y != y: return int(op == 'ne' or k[0] == 'f' and other), 0
        return int({'eq': x == y, 'ne': x != y, 'ge': x >= y, 'gt': x > y, 'le': x <= y, 'lt': x < y}[op]), 0

    def arithmetic(self, op):
        (b, kb), (a, ka) = self.pop(), self.pop()
        name = {'add': '+', 'sub': '-', 'mul': '*', 'div': '/', 'rem': '%', 'and': '&', 'or': '|', 'xor': '^'}[op.split('.')[0]]
        k = 'f8' if 'f8' in (ka, kb) else 'f4' if 'f4' in (ka, kb) else 'i8' if 8 in (SIZE[ka], SIZE[kb]) else 'i4'
        if ka == 'p' or kb == 'p': k = 'p'
        a, b = self.convert(a, 'i8' if ka == 'p' else ka, 'i8' if k == 'p' else k), self.convert(b, 'i8' if kb == 'p' else kb, 'i8' if k == 'p' else k)
        real = 'i8' if k == 'p' else 'u' + k[1] if op.endswith('.un') else k
        if name == '%' and k[0] == 'f':
            x, y = decode(a[0], k), decode(b[0], k)
            return self.push((encode(math.fmod(x, y) if y and x == x and abs(x) != math.inf else math.nan, k), 0), k)
        self.push(self.binary(N('bin', [N('kept', [], (a, real)), N('kept', [], (b, real))], name), real), k)

    def member(self, n): return None

    # ---- memory ---------------------------------------------------------------------------------
    def field(self, op, token):
        t, name, _ = self.file.field(token)
        static, w = op[2:4] == 'sf' or op[:3] == 'sts', self.w
        if '<>O' in str(t) or '<PrivateImplementationDetails>' in str(t):  # what the compiler keeps for later
            if op == 'ldsfld': return self.push(NOTHING, 'p')
            if op == 'stsfld': self.pop(); return
            raise Stop('hidden field')
        owner = self.tree_of(t)
        rows = w.statics(owner) if static else w.layout(owner)
        row = next((r for r in reversed(rows) if r[1] == name), None) or next((r for r in rows if simple(r[1]) == simple(name)), None)
        if row is None:
            auto = re.fullmatch(r'<(.+)>k__BackingField', name)
            row = next((r for r in rows if re.fullmatch(r'<(?:.+\.)?%s>k__BackingField' % re.escape(auto[1].rsplit('.', 1)[-1]), r[1])), None) if auto else None
        if row is None: raise Stop('field %s' % name)
        k = self.kind_of(row[2])
        value = self.pop(k) if op in ('stfld', 'stsfld') else None
        if static: a = self.run.data.tag(('statics', owner)) + row[0]
        else:
            v, have = self.pop()
            if not isinstance(have, str) or have != 'p' and w.is_value(owner):  # a field of a struct that is a value
                return self.push((v[0] >> 8 * row[0] & mask(self.width(k)), v[1] >> 8 * row[0] & mask(self.width(k))), k)
            if v[1] & mask(8): raise Stop('address from nowhere')
            a = self.used_at(v[0]) + row[0] & mask(8)
            if a < 0x10000 <= v[0]: raise Stop('address from nowhere')
        if op in ('stfld', 'stsfld'): return self.put(a, k, value)
        if op in ('ldflda', 'ldsflda'): return self.push((a, 0), 'p')
        return self.fetch(a, k)

    def element(self, op, token):
        name = op.partition('.')[2]
        t = self.type_of(token) if token is not None else None
        k = self.kind_of(t) if t else ELEMENT[name]
        value = self.pop(k) if op.startswith('stelem') else None
        fixed = isinstance(self.stack[-1][0][0], Fixed)
        index, a = self.pop('i4'), self.place()
        if index[1] & mask(4): raise Stop('index from nowhere')
        self.used_at(a)
        i = signed(index[0] & mask(4), 4)
        if not fixed or self.run.data.raw: self.inside(a, i)  # the decompiled text does not show the test of a fixed index
        a += 0x20 + i * self.width(k)
        if value is not None: return self.put(a, k, value)
        if op == 'ldelema': return self.push((a, 0), 'p')
        return self.fetch(a, k)

    def cast(self, op, t):
        v, k = self.pop()
        n, value = N('kept', [], (v, k)), self.w.is_value(t)
        if op == 'box':
            if not value: return self.push(v, k)
            return self.push(self.value(N('box', [n], t)), 'p')
        if op == 'unbox': return self.push(self.value(N('unbox', [n])), 'p')
        if op == 'unbox.any' and value: return self.push(self.value(N('unboxed', [n], t)), self.kind_of(t))
        if op == 'isinst': return self.push(self.value(N('as', [n], t)), 'p')
        if v[1] & mask(8): raise Stop('object from nowhere')
        if v[0] and self.error == 'badcast' and not self.belongs(v[0], t): raise Thrown('badcast')
        return self.push(v, 'p')

    # ---- calls ----------------------------------------------------------------------------------
    def create(self, token):
        s = self.library.find(self.file, token, self.item[1], self.item[2], self.near)
        if isinstance(s, tuple):
            if s[0][0] != 'marray': raise Stop('constructor')
            raise Stop('array with several dimensions')
        given = self.take(s.params)
        t = s.owner
        if self.w.is_value(t):
            a, k = self.run.room(), self.kind_of(t)
            self.run.write(a, self.width(k), NOTHING)
            self.follow(s, [N('raw', [], a), *given])
            return self.push(self.run.read(a, self.width(k), k), k)
        full = self.w.p.full_name(t[1])
        if self.error and self.error in FAULTS.get(full, ()): raise Thrown(self.error)
        a = self.allocate('new', t)
        self.follow(s, [N('raw', [], a), *given])
        self.push((a, 0), 'p')

    def take(self, params):
        out = []
        for t, mode, _ in reversed(params):
            v, k = self.pop()
            if k == 'token': out.append(N('token', [], v[0])); continue
            if mode and v[1]: raise Stop('address from nowhere')
            out.append(N('raw', [], v[0]) if mode else N('kept', [], (v, k)))
        return out[::-1]

    def invoke(self, op, token):
        bound, self.bound = getattr(self, 'bound', None), None
        t, name, this, _, sig, _ = self.file.method(token)
        if t[0] == 'name' and t[1:] == ('Il2cs', ('Private',)): return self.secret(name, token)
        s = self.library.find(self.file, token, self.item[1], self.item[2], self.near)
        if isinstance(s, tuple): raise Stop('method %s' % name)
        given = self.take(s.params)
        if s.name == 'InitializeArray':
            a, row = given[0].v[0][0], (given[1].v & 0xFFFFFF) - 1
            o, size = self.file.initial(row), self.run.data.length.get(a, 0) * self.run.data.unit.get(a, 0)
            return self.run.write(a + 0x20, size, (int.from_bytes(self.file.data[o:o + size], 'little'), 0))
        exact = op == 'call'
        if not s.static:
            v, k = self.pop()
            if v[1] & mask(8) and isinstance(k, str): raise Stop('object from nowhere')
            if bound:
                if self.w.is_value(bound):
                    rows = self.library.methods(self.w.number(bound))
                    short = simple(s.name).rsplit('_', 1)[-1] if '.' in s.name else simple(s.name)
                    hit = next((i for n, x in rows.items() for i in x if (n == short or n.endswith('_' + short)) and self.w.m.methods[i].paramCount == len(s.params) and self.w.m.methods[i].flags & 0x40), None)
                    if hit is not None: s, exact = self.library.names.signature(hit, bound[2] if bound[0] == 'def' else (), s.own), True
                    else: v = self.value(N('box', [N('kept', [], (self.run.read(v[0], self.width(self.kind_of(bound)), self.kind_of(bound)), self.kind_of(bound)))], bound))
                else: v = self.run.read(self.used_at(v[0]), 8, 'p')
            if not v[0] or v[0] < 0x10000 and self.w.is_value(s.owner): raise Thrown('null')
            given.insert(0, N('raw', [], v[0]) if self.w.is_value(s.owner) else N('kept', [], (v, 'p')))
        self.exact = exact
        r = self.follow(s, given)
        if s.returns != VOID or s.ref: self.push(r, 'p' if s.ref else self.kind_of(s.returns))

    def expected(self, sig):
        """The next call of the original when it is this one. C# names the first declaration of a virtual method."""
        run, x, exact = self.run, self.w.m.methods[sig.index], getattr(self, 'exact', True)
        empty = None
        for e in run.trace[run.position:]:
            if e.used or e.kind in ('new', 'box', 'array'): continue
            if e.kind == 'call':
                hit = sig.index in e.key
                if not hit and x.flags & 0x40 and not exact: hit = any(self.overrides(i, sig) for i in e.key)
                if hit and not exact and x.flags & 0x140 == 0x40 and not self.settled(e, sig): raise Differs('calls the override of %s, the original exactly this one' % sig.name)
                if hit and not e.free: return e
                if hit: empty = empty or e
            elif e.kind == 'virtual' and x.flags & 0x40 and x.slot == e.key:
                if not exact: return e
                if not self.w.is_value(sig.owner): raise Differs('calls exactly this %s, the original an override' % sig.name)
            elif e.kind == 'interface' and (x.declaring == e.key[0] and x.slot == e.key[1] or self.implements(sig, *e.key)): return e
            elif e.kind == 'delegate' and sig.name == 'Invoke': return e
            if not e.free: return empty
        if not run.complete and not empty: raise Stop('enough')
        return empty

    def implements(self, sig, interface, slot):
        """Is this what a class has for that method of an interface?"""
        m, d = self.w.m, self.w.m.types[interface]
        if sig.static or not any(t[0] == 'def' and t[1] == interface for t in self.w.interfaces(sig.owner)): return False
        return any(m.methods[i].slot == slot and m.string(m.methods[i].name) == sig.name.rsplit('.', 1)[-1] and m.methods[i].paramCount == len(sig.params) for i in range(d.methodStart, d.methodStart + d.methodCount))

    def overrides(self, i, sig):
        y = self.w.m.methods[i]
        return bool(y.flags & 0x40) and simple(self.w.m.string(y.name)).rsplit('_', 1)[-1] == simple(sig.name).rsplit('_', 1)[-1] and y.paramCount == len(sig.params)

    def settled(self, e, sig):
        """Can only one method be meant, although the call goes through the object's table?"""
        m = self.w.m
        for i in e.key:
            y = m.methods[i]
            if (i == sig.index or self.overrides(i, sig)) and (y.flags & 0x20 or m.types[y.declaring].flags & 0x100 or self.w.is_value(('def', y.declaring, ()))): return True
        me = e.args[0][0][0] if e.args else 0
        return me in self.run.data.kind

    def follow(self, sig, args, n=None):
        if sig.returns == VOID and self.library.empty(sig.index):
            e = next((e for e in self.run.trace[self.run.position:] if not e.used and not e.free), None)
            if not (e and (e.kind != 'call' or sig.index in e.key) and self.expected(sig)): return NOTHING
        e = self.expected(sig)
        if e and e.kind == 'call' and args and e.args and (self.inside_first and len(e.key) > 1 or not self.alike(sig, args[0], e.args[0])):  # that is another call of the same function: here the original did it itself
            given = [(x.v[0] if x.k == 'kept' else (x.v, 0), 0) for x in args if x.k in ('kept', 'raw')]
            known = self.small(sig, given) if len(given) == len(args) else None
            if known is not None: return known
        return super().follow(sig, args, n)

    def alike(self, sig, x, row):
        (old, inside, content, local, _) = row
        if x.k == 'raw' and content:
            v = self.run.read(x.v, inside, 'u1')
            known = mask(inside) & ~content[1] & ~v[1]
            t = sig.owner if not sig.static else sig.params[0][0]
            if inside > 8: known &= self.used(t, inside)
            return v[0] & known == content[0] & known
        if x.k != 'kept': return True
        (v, undefined), kind = x.v
        want = content or old
        return (v ^ want[0]) & ~want[1] & ~undefined & mask(min(self.width(kind), inside or 8, 8 if not content else 1 << 9)) == 0

    def model(self, sig, given, types):
        known = self.small(sig, given)
        if known is not None: return known
        where = self.library.compiled(sig.index)
        if where and self.depth < 4: return self.within(where, sig, [g[0] for g in given])  # the compiler has put a method of the game itself into its caller
        return super().model(sig, given, types)

    def within(self, where, sig, given):
        m = Compiled(self.library, self.run, self.l, (sig.index, sig.cls, sig.own), self.error)
        m.sig, m.depth, m.private, m.secrets, m.inside_first = sig, self.depth + 1, self.private, self.secrets, self.inside_first
        r = m.execute(*where, given)
        return r[0] if r else NOTHING

    def parts(self, op, t, given, whole):
        """A calculation with every field of a vector."""
        bits, undefined = 0, 0
        for row in self.w.layout(t):
            x, u = self.component(op, [(g[0][0] >> 8 * row[0] & mask(4), g[0][1] >> 8 * row[0] & mask(4)) if v else g[0] for g, v in zip(given, whole)])
            bits, undefined = bits | (x & mask(4)) << 8 * row[0], undefined | (u & mask(4)) << 8 * row[0]
        return bits, undefined

    def small(self, sig, given):
        """Methods of libraries that the original has inside its own code."""
        w, run, names = self.w, self.run, self.library.names
        full = w.p.full_name(w.number(sig.owner)).split('<')[0] if w.number(sig.owner) is not None else ''
        owner = sig.owner
        if full in ('System.Math', 'System.MathF', 'UnityEngine.Mathf', 'System.Single', 'System.Double') and sig.static:
            k = self.kind_of(sig.params[0][0]) if sig.params else 'f4'
            x = [decode(g[0][0], k) for g in given]
            if sig.name in ('IsNaN', 'IsInfinity', 'IsFinite'): return int({'IsNaN': x[0] != x[0], 'IsInfinity': abs(x[0]) == math.inf, 'IsFinite': x[0] == x[0] and abs(x[0]) != math.inf}[sig.name]), 0
            back = self.kind_of(sig.returns)
            name = {'Abs': 'ABS', 'Sqrt': 'SQRT', 'Floor': 'FLOOR', 'FloorToInt': 'FLOOR', 'Ceiling': 'CEIL', 'Ceil': 'CEIL', 'Truncate': 'TRUNC'}.get(sig.name, sig.name)
            return self.made_up(name, [N('kept', [], (g[0], k)) for g in given], back)
        if sig.name == '.ctor' and w.is_value(owner) and len(sig.params) <= len(w.layout(owner)):  # Vector3(x, y, z)
            rows, at = {r[1].lower().replace('m_', ''): r for r in w.layout(owner)}, given[0][0][0]
            if all(p[2].lower() in rows for p in sig.params):
                run.write(at, w.size(owner), NOTHING)
                for (v, _), p in zip(given[1:], sig.params):
                    r = rows[p[2].lower()]
                    k = self.kind_of(r[2])
                    run.write(at + r[0], self.width(k), v, k)
                return NOTHING
        op = {'op_Addition': '+', 'op_Subtraction': '-', 'op_Multiply': '*', 'op_Division': '/', 'op_UnaryNegation': '-'}.get(sig.name)
        if op and full in VECTORS and sig.returns == owner: return self.parts(op, owner, given, [p[0] == owner for p in sig.params])
        if full == 'UnityEngine.Quaternion' and sig.name in ('Euler', 'get_eulerAngles'):
            inner = {n: names.signature(i[0], (), ()) for n, i in self.library.methods(w.number(owner)).items() if n in ('Internal_FromEulerRad', 'Internal_ToEulerRad', 'Internal_MakePositive')}
            vector = inner['Internal_FromEulerRad'].params[0][0]
            def times(v, k): return self.parts('*', vector, [(v, 0), ((encode(k, 'f4'), 0), 0)], [True, False])
            def ask(name, v, t): return self.follow(inner[name], [N('kept', [], (v, self.kind_of(t)))])
            if sig.name == 'get_eulerAngles': return ask('Internal_MakePositive', times(ask('Internal_ToEulerRad', run.read(given[0][0][0], 16, self.kind_of(owner)), owner), 57.29578), vector)
            v = given[0][0] if len(given) == 1 else (sum((g[0][0] & mask(4)) << 32 * i for i, g in enumerate(given)), sum((g[0][1] & mask(4)) << 32 * i for i, g in enumerate(given)))
            return ask('Internal_FromEulerRad', times(v, 0.017453292), vector)
        if full == 'System.Type' and sig.name == 'GetTypeFromHandle': return given[0][0][0] - 0x20, given[0][0][1]
        if full == 'System.String' and sig.name in ('get_Length', 'get_Chars'):
            me = given[0][0][0]
            if me < 0x10000: raise Thrown('null')
            if sig.name == 'get_Length': return run.read(me + 0x10, 4, 'i4')
            return run.read(me + 0x14 + 2 * signed(given[1][0][0] & mask(4), 4), 2, 'u2')
        if full == 'System.Threading.Interlocked' and sig.name == 'CompareExchange':
            place, new, old = given[0][0][0], given[1][0], given[2][0]
            k = self.kind_of(sig.returns)
            run.write(place, self.width(k), new, k)
            return old  # nobody else changes it in the meantime
        if full == 'System.BitConverter' and sig.name in ('Int32BitsToSingle', 'SingleToInt32Bits', 'Int64BitsToDouble', 'DoubleToInt64Bits'): return given[0][0]
        if sig.name == 'GetType' and full in ('', 'System.Object') and not sig.params and HEAP <= given[0][0][0] < FRAME: return KLASS + given[0][0][0] - HEAP, 0
        if full == 'System.Type' and sig.name in ('op_Equality', 'op_Inequality'): return self.binary(N('bin', [N('kept', [], (g[0], 'u8')) for g in given], '==' if sig.name == 'op_Equality' else '!=', 'bool'), 'u8')
        if full == 'Unity.Collections.NativeArray' and sig.name == 'get_IsCreated':
            v = run.read(given[0][0][0] + next(r[0] for r in w.layout(owner) if r[1] == 'm_Buffer'), 8, 'p')
            return int(v[0] != 0), v[1] and 1
        if sig.name == 'GetUninitializedObject':
            t = next((k[1] for k, v in run.data.tags.items() if v == given[0][0][0] and k[0] == 'class'), None)
            if t: return self.allocate('new', t), 0
        if full == 'Unity.Collections.NativeArray' and sig.name in ('get_Item', 'set_Item'):
            rows = {r[1]: r[0] for r in w.layout(owner)}
            buffer = run.read(given[0][0][0] + rows['m_Buffer'], 8, 'p')
            if buffer[1] or given[1][0][1] & mask(4): raise Stop('index from nowhere')
            k = self.kind_of(owner[2][0])
            a = buffer[0] + signed(given[1][0][0] & mask(4), 4) * self.width(k)
            if sig.name == 'get_Item': return run.read(a, self.width(k), k)
            run.write(a, self.width(k), given[2][0], k)
            return NOTHING
        if full in ('UnityEngine.LayerMask', 'UnityEngine.RenderingLayerMask') and sig.name == 'op_Implicit': return given[0][0]
        if full == 'System.Type' and sig.name == 'get_TypeHandle': return given[0][0][0] + 0x20, given[0][0][1]
        if owner[0] != 'def': return None
        what = names.accessor(sig.index)
        plain, rows = len(sig.params) == (sig.returns == VOID), w.statics(owner) if sig.static else w.layout(owner)
        if not plain: return None
        writing = sig.returns == VOID
        for r in rows:
            hit = r[1] == '<%s>k__BackingField' % (what[1] if what else '')
            if what and not hit:
                hit = names.property(owner, r[1], writing) == what[1] or not writing and names.constant(owner[1], r[1]) == what[1] or not sig.static and (names.setters if writing else names.getters)(owner[1]).get(r[0]) == what[1]
                hit = hit or full == 'System.Collections.Generic.List' and r[1] == '_size' and what[1] == 'Count' or full == 'System.Nullable' and r[1].lower() == what[1].lower()
            elif not what: hit = names.method(owner, r[1], writing) == sig.name
            if not hit: continue
            k = self.kind_of(r[2])
            a = run.data.tag(('statics', owner)) + r[0] if sig.static else given[0][0][0] + r[0]
            if a < 0x10000: raise Thrown('null')
            if writing: run.write(a, self.width(k), given[-1][0], k); return NOTHING
            return run.read(a, self.width(k), k)
        return None

    def made_up(self, name, args, kind):
        c = {'f4': 'float', 'f8': 'double', 'i4': 'int', 'i8': 'longlong'}.get(kind, 'int')
        n = N('math', args, name, c)
        old, self.kind = self.kind, lambda x: kind if x is n else Compiled.kind(self, x)
        try: return self.math(n)
        finally: del self.kind

    def secret(self, name, token):
        """Il2cs.Private.Get, Set and With."""
        _, _, _, _, sig, own = self.file.method(token)
        own = [self.tree_of(t) for t in own]
        kind = self.kind_of(own[-1])
        value = self.pop(kind) if name != 'Get' else None
        text, _ = self.pop()
        text = next(k[1] for k, v in self.run.data.tags.items() if v == text[0])
        target, have = self.pop()
        if name == 'With':
            row = next(r for r in self.w.layout(own[0]) if r[1] == text)
            size = self.width(kind)
            bits, undefined = (x & ~(mask(size) << 8 * row[0]) | (v & mask(size)) << 8 * row[0] for x, v in zip(target, value))
            return self.push((bits, undefined), self.kind_of(own[0]))
        key = next((k for k, v in self.run.data.tags.items() if v == target[0] - 0x20 and k[0] == 'class'), None)
        if key: t, base, rows = key[1], self.run.data.tag(('statics', key[1])), self.w.statics(key[1])
        elif len(own) == 2: t, base, rows = own[0], target[0], self.w.layout(own[0])
        else:
            known = self.secrets.get(text)
            if not known: raise Stop('private field of an unknown class')
            t, base, rows = known, target[0], self.w.layout(known)
        row = next((r for r in rows if r[1] == text), None)
        if row is None: raise Stop('private field')
        if base < 0x10000: raise Thrown('null')
        if name == 'Set': return self.put(base + row[0], kind, value)
        self.fetch(base + row[0], kind)


def compare(library, lift, item, seed):
    def any_of(raw):
        first = None
        for guess, inside in ((True, False), (False, False), (True, True), (False, True)):
            try: return attempt(library, lift, item, seed, guess, inside, raw)
            except (Differs, Stop) as e: first = first or e
        raise first
    result = any_of(False)
    if getattr(lift, 'plain', None):
        try: any_of(True)
        except Differs as e: raise Differs('before cleaning: ' + str(e))
        except Stop: pass
    return result


def attempt(library, lift, item, seed, guess, inside=False, raw=False):
    """inside: when one machine function stands for several methods and the original could also have read the field itself, it did."""
    from .flow import everything
    world, where = library.w, library.compiled(item[0])
    if where is None: raise Stop('not compiled')
    data = Data(world, seed)
    data.raw = raw
    data.guess, data.special = guess, special(lift) if seed % 3 else ()
    first, result, error, values, private = original(world, data, lift)
    calls = sum(not e.free for e in first.trace)
    if seed % 2 and calls and any(s.k == 'try' for s in everything(lift.start)):
        data = Data(world, seed)
        data.raw = raw
        data.guess, data.special = guess, special(lift) if seed % 3 else ()
        first, result, error, values, private = original(world, data, lift, seed * 7919 % calls)
    run = Run(data, first.trace)
    run.complete = first.complete
    m = Compiled(library, run, lift, item, error)
    m.private, m.secrets, m.inside_first = private, secrets(library, lift), inside
    given = []
    for name, (t, own, mode) in lift.param.items():
        v = values.get(name, NOTHING)
        c = lift.low.local.get(name, '')
        if world.is_value(t) and t[0] != 'ptr' and not mode and c.endswith('*'): v = v[0], 0, 'here'
        given.append(v)
    raised, got = None, None
    try: got = m.execute(*where, given)
    except Thrown as e: raised = e.args[0]
    if not first.complete: return 'same so far'
    if raised == 'null' and not error:
        e = next((e for e in first.trace[run.position:] if not e.used and not e.free), None)
        if e and e.args and e.args[0][0] == NOTHING: return 'same'
    if error or raised:
        if bool(error) != bool(raised): raise Differs('throws %s instead of %s' % (raised, error))
        if error != 'planned' or raised != 'planned': return 'same'
    left = next((e for e in first.trace[run.position:] if not e.used and not e.free), None)
    if left: raise Differs('does not call ' + left.name)
    run.same_writes(first.writes, private)
    if lift.sig.returns != VOID and result and not error:
        (a, b), have = got or (NOTHING, 0)
        size = min(result[1], have)
        known = mask(size) & ~result[0][1] & m.used(lift.sig.returns, size)
        if a & known != result[0][0] & known or b & known: raise Differs('returns %s instead of %s' % ('?' if b & known else hex(a & mask(size)), hex(result[0][0] & mask(size))))
    return 'same'


def secrets(library, lift):
    """{private field: class} for the objects whose hidden fields the function reaches."""
    from .flow import everything, nodes
    if not hasattr(lift, 'hidden_fields'):
        rows = lift.hidden_fields = {}
        for s in everything(lift.body):
            for a in s.a:
                for n in nodes(a):
                    if n.k != 'load': continue
                    try: _, steps, _ = lift.place(n)
                    except Failure: continue
                    for x in steps:
                        if x[0] == 'f' and x[2]: rows.setdefault(x[1], x[2])
    return lift.hidden_fields
