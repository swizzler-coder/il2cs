"""Turns compiler-shaped statements back into the way people write them. Every step keeps the order of side effects."""
import struct
from . import inlined
from .flow import Var, clone, effects, everything, lists, nodes, reads
from .lift import FLOAT, LEAVE, BOOL, Failure, bare, same, strip_numbers
from .lower import Access, N
from .world import Function

RADIANS = 0.017453292


def times(y, k):
    """What is multiplied by that number."""
    y = strip_numbers(y)
    rows = [(strip_numbers(b), a) for a, b in (y.a, y.a[::-1])] if y.k in ('vec', 'bin') and y.v[0] == '*' and len(y.a) == 2 else ()
    return next((a for b, a in rows if b.k == 'num' and abs(float(b.v) / k - 1) < 1e-7), None)


def degrees(y):
    """The same for an angle that was turned into radians; a fixed number has already been multiplied."""
    y = strip_numbers(y)
    if y.k != 'num' or isinstance(y.v, bool): return times(y, RADIANS)
    def f(v): return struct.unpack('<f', struct.pack('<f', v))[0]
    d = next((d for d in (round(float(y.v) / RADIANS, i) for i in range(6)) if f(f(d) * f(RADIANS)) == f(float(y.v))), None)
    return None if d is None else N('num', [], d, 'float')


VECTORS = ('UnityEngine.Vector2', 'UnityEngine.Vector3', 'UnityEngine.Vector4', 'UnityEngine.Color')
PURE = ('num', 'null', 'text', 'class', 'typeref', 'zero')

INVERSE = {'==': '!=', '!=': '==', '<': '>=', '>=': '<', '>': '<=', '<=': '>'}
TRUE = lambda n: n.k == 'num' and bool(n.v)


CURRENT = lambda name: name.lower().endswith(('current', '_currentkey', '_currentvalue'))


def nothing(n):
    """(x, True) of 'x is null', (x, False) of 'x is not null'"""
    if n.k != 'bin' or n.v not in ('==', '!=') or bare(n.a[1]).k not in ('null', 'num') or bare(n.a[1]).k == 'num' and bare(n.a[1]).v: return None
    return bare(n.a[0]), n.v == '=='


def negate(lift, n):
    if n.k == 'un' and n.v == '!': return n.a[0]
    if n.k == 'num': return N('num', [], not n.v, 'bool')
    if n.k == 'bin' and n.v in INVERSE:
        floats = any(lift.typ(x) in (('prim', 12), ('prim', 13)) for x in n.a)
        if n.v in ('==', '!=') or not floats:  # with NaN, !(a < b) is not a >= b
            new = N('bin', n.a, INVERSE[n.v], 'bool')
            new.was = n.was
            return new
    if n.k == 'bin' and n.v in ('&&', '||'): return N('bin', [negate(lift, x) for x in n.a], '||' if n.v == '&&' else '&&', 'bool')
    return N('un', [n], '!', 'bool')


def ends(body): return bool(body) and (body[-1].k in LEAVE or body[-1].k == 'try' and body[-1].c == 'finally' and ends(body[-1].v[0]) or body[-1].k in ('if', 'try') and ends(body[-1].v[0]) and ends(body[-1].v[1]))


def order(s):
    """Expressions of a statement in evaluation order, as (node, conditional)."""
    def visit(n, maybe):
        for i, x in enumerate(n.a): yield from visit(x, maybe or i > 0 and (n.k == 'cond' or n.k == 'bin' and n.v in ('&&', '||')))
        yield n, maybe
    if s.k == 'set':
        for x in s.a[0].a: yield from visit(x, False)
        yield from visit(s.a[1], False)
    elif s.k in ('do', 'return', 'switch', 'if', 'throw', 'chain'):
        for x in s.a: yield from visit(x, False)


def breaks(body, word='break'):
    for s in body:
        if s.k == word: return True
        if s.k in ('if', 'try') and any(breaks(x, word) for x in s.v): return True
        if s.k == 'switch' and word == 'continue' and breaks(s.v, word): return True
    return False


class Tidy:
    def __init__(self, lift):
        self.l, self.w = lift, lift.w
        self.unset()
        lift.body = self.structs(self.objects(lift.body))
        self.settle()
        self.changed = False
        for _ in range(12):
            self.changed = False
            lift.body = inlined.objects(self, lift.body)
            if not self.changed: break
            self.settle()
        lift.body = inlined.base(self, lift.body)
        if self.changed: self.settle()
        lift.body = self.each(lift.body, self.loops)
        for _ in range(6):  # loops inside loops
            self.count()
            lift.body = self.each(lift.body, self.finals)
            self.count()
            self.changed = False
            lift.body = self.each(self.jumps(lift.body), self.foreach)
            if not self.changed: break
        if lift.body and lift.body[-1].k == 'return' and not lift.body[-1].a: lift.body.pop()
        self.count()
        lift.body = self.each(lift.body, self.changes)
        if lift.sig.name == '.ctor' and self.w.is_value(lift.sig.owner): lift.body = self.each(lift.body, self.apart)

    def unset(self):
        """Struct locals that are cleared piece by piece at the start: C# does that where it declares them."""
        out, met = [], set()
        body = self.l.body
        for i, s in enumerate(body):
            if s.k == 'label': out += body[i:]; break
            to = s.a[0] if s.k == 'set' and s.v != 'ref' else None
            if to is not None and to.k == 'cell' and not to.v.var.param and to.v.var not in met and to.v.var.type and to.v.var.type[0] == 'def' and self.w.is_value(to.v.var.type) and self.w.layout(to.v.var.type) and self.empty(s.a[1]):
                to.v.var.zeroed = True
                continue
            met |= {n.v.var for y in everything([s]) for x in y.a for n in nodes(x) if n.k == 'cell'}
            out.append(s)
        self.l.body = out

    def empty(self, n):
        while n.k in ('cast', 'typed'): n = n.a[0]
        return n.k in ('null', 'zero') or n.k == 'num' and not n.v and not str(n.v).startswith('-') or n.k == 'make' and all(self.empty(x) for x in n.a)

    def coalesce(self):
        """A local that only becomes a field of a struct later on is that field: t = a.x; s.y = a.y; s.x = t; is s = a;"""
        rows = []
        def walk(statements, path):
            for s in statements:
                rows.append((s, path))
                for x in lists(s): walk(x, path + (s,) if s.k in ('while', 'dowhile', 'for', 'foreach') else path)
        walk(self.l.body, ())
        labels = {s.v for s, _ in rows if s.k == 'label'}
        spots = {s.v: k for k, (s, _) in enumerate(rows) if s.k == 'label'}
        if any(s.k == 'try' or s.k == 'goto' and spots.get(s.v, -1) < k for k, (s, _) in enumerate(rows)): return
        for i, (s, path) in enumerate(rows):
            if s.k != 'set' or s.v == 'ref' or s.a[0].k != 'cell': continue
            to, x = s.a[0], s.a[1]
            while x.k in ('cast', 'typed'): x = x.a[0]
            if x.k != 'cell' or x.v.var is to.v.var or x.v.var.param or to.v.var.param or to.v.size >= to.v.var.size or x.v.size != to.v.size or x.v.lo != x.v.var.lo: continue
            v, u = x.v.var, to.v.var
            if len(self.sets.get(v, ())) < 1 or any(n.v.size > to.v.size for n in self.uses.get(v, ())) or any(d.a[0].v.size != v.size for d in self.sets[v]) or any(id(n) in self.pointed or n.v.define for n in self.uses[v]): continue
            if not u.type or u.type[0] != 'def' or not self.w.is_value(u.type): continue
            lo, hi = to.v.lo, to.v.lo + to.v.size
            where = [k for k, (y, _) in enumerate(rows) if y.k == 'set' and y.a[0].k == 'cell' and y.a[0].v.var is v]
            if max(where) > i or any(rows[k][1] != path for k in where): continue
            if any(n.v.lo + n.v.size > v.lo + to.v.size for n in self.uses[v]): continue
            a, b = min(where), i
            if any(y.k == 'goto' and (a <= k <= b) != (a <= spots[y.v] <= b) or y.k in ('break', 'continue') and a <= k <= b and rows[k][1] == path for k, (y, _) in enumerate(rows)): continue  # some ways lead past it
            def touches(k):
                y = rows[k][0]
                return any(n.k == 'cell' and n.v.var is u and (id(n) in self.pointed or n.v.lo < hi and lo < n.v.lo + n.v.size) for x in y.a for n in nodes(x))
            if any(touches(k) for k in range(min(where), i)): continue
            if any(n.k == 'cell' and n.v.var is v for k in range(min(where)) for x in rows[k][0].a for n in nodes(x)): continue
            late = [k for k in range(i + 1, len(rows)) if touches(k) and rows[k][0].k == 'set' and rows[k][0].a[0].k == 'cell' and rows[k][0].a[0].v.var is u]
            if any(n.k == 'cell' and n.v.var is v for k in range(i + 1, len(rows)) for x in rows[k][0].a for n in nodes(x)) and (late or any(id(n) in self.pointed for n in self.uses.get(u, ()))): continue
            c = to.c
            for y, _ in rows:
                for x in y.a:
                    for n in nodes(x):
                        if n.k == 'cell' and n.v.var is v:
                            a = Access(to.v.store, lo + n.v.lo - v.lo, min(n.v.size, to.v.size), to.v.agg if n.v.size >= to.v.size else None, None, None, c if n.v.size >= to.v.size else n.c)
                            a.var = u
                            n.v, n.c = a, a.c
            for m in (self.l.memo, self.l.places, self.l.chosen): m.clear()
            def drop(statements): return [y for y in statements if y is not s]
            self.l.body = self.each(self.l.body, drop)
            self.changed = True
            self.count()
            return

    def changes(self, statements):
        """v = new T { a = w.a, b = w.b, c = 1 } is v = w; v.c = 1;"""
        out, w = [], self.w
        for s in statements:
            out.append(s)
            if s.k != 'set' or s.v == 'ref' or s.a[1].k != 'make' or s.a[0].k != 'cell' or not s.a[1].v or s.a[1].v[0] != 'def' or s.a[0].v.size != w.size(s.a[1].v): continue
            to, owner = s.a[0], s.a[1].v
            rows = w.layout(owner)
            if len(rows) != len(s.a[1].a) or len(rows) < 3 or any(effects(x) for x in s.a[1].a) or any(n.k == 'cell' and n.v.var is to.v.var for x in s.a[1].a for n in nodes(x)): continue
            sources = []
            for r, x in zip(rows, s.a[1].a):
                y = self.uncast(x, r[2])
                p = self.container(y) if y.k in ('cell', 'load') else None
                sources.append((y, self.base(y, p[1])) if p and p[0] == owner and p[1] == r[0] else None)
            best = max((x for x in sources if x), key=lambda x: sum(1 for y in sources if y and self.alike(x[1], y[1])), default=None)
            if best is None: continue
            same_ = [bool(y) and self.alike(best[1], y[1]) for y in sources]
            if sum(same_) < 2 or sum(same_) * 2 < len(rows): continue
            i = sources.index(best)
            c = w.native.ctype(owner).lstrip('=')
            out[-1] = N('set', [to, self.lift_up(best[0], rows[i][0], w.size(owner), owner, c)], None, c)
            for r, x, k in zip(rows, s.a[1].a, same_):
                if k: continue
                size = w.size(r[2]) if w.is_value(r[2]) else 8
                c = w.native.ctype(r[2]).lstrip('=')
                a = Access(to.v.store, to.v.lo + r[0], size, r[2] if w.is_value(r[2]) and w.layout(r[2]) else None, None, None, c)
                a.var = to.v.var
                out.append(N('set', [N('cell', [], a, c), x], None, c))
            for m in (self.l.memo, self.l.places, self.l.chosen): m.clear()
        return out

    def apart(self, statements):
        """A constructor of a struct sets field after field: it cannot use itself to make the whole."""
        out, owner, w = [], self.l.sig.owner, self.w
        for s in statements:
            t = s.a[0] if s.k == 'set' else None
            if t is None or t.k != 'load' or t.v[0] or t.v[1] or t.v[2] != w.size(owner) or s.a[1].k != 'make' or s.a[1].v != owner or t.a[0].k != 'cell' or t.a[0].v.var.param != next(iter(self.l.param), None): out.append(s); continue
            for r, x in zip(w.layout(owner), s.a[1].a):
                c = w.native.ctype(r[2]).lstrip('=')
                out.append(N('set', [N('load', [clone(t.a[0])], (r[0], (), w.size(r[2]) if w.is_value(r[2]) else 8), c), x], None, c))
        for m in (self.l.memo, self.l.places, self.l.chosen): m.clear()
        return out

    def jumps(self, body):
        """Without jumps to the next statement, and without the labels nobody needs."""
        def drop(statements):
            return [s for i, s in enumerate(statements) if s.k != 'goto' or i + 1 == len(statements) or statements[i + 1].k != 'label' or statements[i + 1].v != s.v]
        body = self.each(body, drop)
        used = {s.v for s in everything(body) if s.k == 'goto'}
        return self.each(body, lambda statements: [s for s in statements if s.k != 'label' or s.v in used])

    def settle(self):
        lift = self.l
        for _ in range(12):
            self.count()
            self.changed = False
            lift.body = self.dead(lift.body)
            self.count()
            lift.body = self.each(lift.body, self.inline)
            lift.body = self.each(lift.body, self.again)
            self.count()
            lift.body = self.each(lift.body, self.sink)
            self.count()
            lift.body = self.each(lift.body, self.shapes)
            lift.body = self.each(lift.body, self.fields)
            lift.body = self.each(lift.body, self.assembled)
            lift.body = self.each(lift.body, self.filled)
            self.direct()
            lift.body = self.each(lift.body, self.collections)
            lift.body = self.each(lift.body, self.handles)
            self.remake()
            self.count()
            self.angles()
            self.regroup()
            self.coalesce()
            if not self.changed: break

    def each(self, statements, f):
        for s in statements:
            if s.k in ('if', 'for', 'try'): s.v = tuple(self.each(x, f) for x in s.v)
            elif s.k in ('while', 'dowhile', 'switch', 'block', 'foreach'): s.v = self.each(s.v, f)
        return f(statements)

    def count(self):
        self.uses, self.sets, self.pointed = {}, {}, set()
        for s in everything(self.l.body):
            for i, x in enumerate(s.a):
                for n in nodes(x):
                    if n.k in ('ref', 'addr') and n.a[0].k == 'cell': self.pointed.add(id(n.a[0]))
                    if n.k != 'cell': continue
                    if s.k == 'set' and n is s.a[0]: self.sets.setdefault(n.v.var, []).append(s)
                    else: self.uses.setdefault(n.v.var, []).append(n)

    # ---- objects --------------------------------------------------------------------------------
    def constructor(self, s, before):
        """(signature, arguments) when the statement only calls a constructor."""
        if s.k != 'do' or s.a[0].k != 'call': return None
        n = s.a[0]
        sig, args = self.l.target(n)
        return (sig, args) if sig.name == '.ctor' else None

    def objects(self, statements):
        """An allocation and the constructor call after it are one 'new'."""
        out = []
        for s in statements:
            if s.k in ('if', 'for', 'try'): s.v = tuple(self.objects(x) for x in s.v)
            elif s.k in ('while', 'dowhile', 'switch', 'block'): s.v = self.objects(s.v)
            c = self.constructor(s, out)
            if c:
                sig, args = c
                x = bare(args[0])
                if sig.owner == ('prim', 28): continue  # does nothing
                if x.k == 'cell' and x.v.var.param == next(iter(self.l.param), None) and not self.l.sig.static:
                    out.append(N('chain', args, sig))
                    continue
                if x.k == 'cell':
                    v = x.v.var
                    at = next((i for i in range(len(out) - 1, -1, -1) if out[i].k == 'set' and out[i].a[0].k == 'cell' and out[i].a[0].v.var is v), None)
                    if at is not None and bare(out[at].a[1]).k == 'new0':
                        t = bare(out[at].a[1]).v
                        def uses(rows): return any(n.k == 'cell' and n.v.var is v for y in everything(rows) for z in y.a for n in nodes(z))
                        early = [y for y in out[at + 1:] if uses([y])]
                        copies = [y for y in early if y.k == 'set' and y.a[0].k == 'cell' and y.a[0].v.var is not v and bare(y.a[1]).k == 'cell' and bare(y.a[1]).v.var is v]  # already kept elsewhere
                        early = [y for y in early if not any(y is z for z in copies)]
                        if sig.owner != t: out.append(s); continue  # the constructor was inlined, up to the one it calls itself
                        if early: raise Failure('object used before its constructor')
                        out = [y for y in out if not any(y is x for x in copies)]
                        value = N('new', args[1:], (t, sig), out[at].a[1].c)
                        s = N('set', [out[at].a[0], value], None, out[at].c)
                        del out[at]
                        out.append(s)
                        out += copies
                        continue
                if x.k == 'ref':
                    target = x.a[0]
                    if target.k == 'cell':
                        target.v.use = False
                    out.append(N('set', [target, N('new', args[1:], (sig.owner, sig))], None, target.c))
                    continue
                if self.w.is_value(sig.owner) and x.k == 'cell':
                    out.append(N('set', [N('load', [x], (0, (), self.w.size(sig.owner)), ''), N('new', args[1:], (sig.owner, sig))]))
                    continue
                raise Failure('constructor call')
            out.append(s)
        return self.iterators(out)

    def iterators(self, statements):
        """Constructors of generated iterators only store a number and always end up inside their callers."""
        for i, s in enumerate(statements):
            n = bare(s.a[1]) if s.k == 'set' and s.a[0].k == 'cell' else None
            if n is None or n.k != 'new0' or n.v[0] != 'def': continue
            t, m = n.v, self.w.m
            d = m.types[t[1]]
            if not m.string(d.name).startswith('<'): continue
            ctor = next((k for k in range(d.methodStart, d.methodStart + d.methodCount) if m.string(m.methods[k].name) == '.ctor'), None)
            if ctor is None or m.methods[ctor].paramCount != 1: continue
            for j in range(i + 1, min(i + 4, len(statements))):
                p = statements[j]
                if p.k == 'set' and p.a[0].k == 'load' and bare(p.a[0].a[0]).k == 'cell' and bare(p.a[0].a[0]).v.var is s.a[0].v.var and self.field(p.a[0]) == '<>1__state':
                    n.k, n.a, n.v = 'new', [p.a[1]], (t, self.l.names.signature(ctor, t[2]))
                    del statements[j]
                    for q in statements[j:j + 3]:  # the constructor of an IEnumerable also remembers its thread
                        if q.k == 'set' and q.a[0].k == 'load' and bare(q.a[0].a[0]).k == 'cell' and bare(q.a[0].a[0]).v.var is s.a[0].v.var and self.field(q.a[0]) == '<>l__initialThreadId':
                            x, thread = bare(q.a[1]), lambda n: bare(n).k == 'call' and bare(n).v.name.endswith('get_CurrentManagedThreadId')
                            first = next((y for y in statements[j:j + 3] if y.k == 'set' and x.k == 'cell' and same(y.a[0], x) and thread(y.a[1])), None)
                            if first is None and not thread(x): break
                            statements[:] = [y for y in statements if y is not q and y is not first]
                            break
                    break
        return statements

    def field(self, n):
        try: _, steps, _ = self.l.place(n)
        except Failure: return None
        return steps[-1][1] if steps and steps[-1][0] == 'f' else None

    def structs(self, statements): return statements

    # ---- dead code ------------------------------------------------------------------------------
    def dead(self, statements):
        out = []
        for s in statements:
            if s.k in ('if', 'for', 'try'): s.v = tuple(self.dead(x) for x in s.v)
            elif s.k in ('while', 'dowhile', 'switch', 'block'): s.v = self.dead(s.v)
            if s.k == 'set' and s.a[0].k == 'cell' and s.a[0].v.var not in self.uses and s.a[0].v.var.param not in self.byref():
                self.changed = True
                if effects(s.a[1]): out.append(N('do', [s.a[1]]))
                continue
            if s.k == 'if' and not s.v[0] and not s.v[1]:
                self.changed = True
                if effects(s.a[0]): out.append(N('do', [s.a[0]]))
                continue
            if s.k == 'set' and same(s.a[0], s.a[1]): self.changed = True; continue
            out.append(s)
        return out

    def byref(self): return ()

    # ---- putting values where they are used -----------------------------------------------------
    def inline(self, statements):
        i = len(statements) - 2
        while i >= 0:
            s = statements[i]
            if s.k == 'set' and s.a[0].k == 'cell' and self.move(statements, i):
                del statements[i]
                self.changed = True
                i = min(i, len(statements) - 1)
            i -= 1
        return statements

    def move(self, statements, i):
        s = statements[i]
        v, value = s.a[0].v.var, s.a[1]
        if v.param or s.a[0].v.size != v.size or len(self.sets.get(v, ())) != 1: return False
        uses = self.uses.get(v, ())
        if not uses or any(u.v.define for u in uses): return False
        if value.k not in ('cell', 'load') and any(id(u) in self.pointed for u in uses): return False  # only places have an address
        simple = value.k in PURE and value.k != 'zero'
        if value.k == 'cell' and value.v.var.param and not self.sets.get(value.v.var) and value.v.size == value.v.var.size == v.size and value.v.var.type == v.type and v.type and (v.type[0] != 'ptr') \
                and not any(id(u) in self.pointed or u.v.size != v.size for u in uses) and not any(id(u) in self.pointed or u.v.define for u in self.uses.get(value.v.var, ())):  # a second name for a parameter
            for u in uses: self.put(u, value, v.type)
            return True
        if len(uses) != 1 and not simple: return False
        if simple:
            if value.k in ('num', 'null') and v.type and any(u.v.size != v.size for u in uses): return False
            t = v.type
            for u in uses: self.put(u, value, t)
            return True
        use = uses[0]
        if value.k == 'zero' or value.k in ('make', 'vec') and use.v.size != v.size: return False
        cells = {n.v.var for n in nodes(value) if n.k == 'cell'}
        effect, heap = effects(value), self.unsettled(value)
        touched = self.touched(value)
        for j in range(i + 1, len(statements)):
            t = statements[j]
            before, found = [], None
            for n, maybe in order(t):
                if n is use: found = maybe; break
                before.append(n)
            if found is not None:
                if effect and found: return False
                calls = any(n.k in ('call', 'pcall', 'icall', 'vcall', 'new', 'exchange') for n in before)
                if (effect or heap) and calls: return False
                if effect and any(n.k in ('load', 'statics') and not self.constant(n) for n in before): return False
                if effect and any(n.k == 'cell' and n.v.var in touched for n in before): return False
                self.put(use, value, v.type)
                self.uses[v] = []
                return True
            if t.k in ('label', 'case', 'default') and (effect or heap): return False
            if t.k in ('while', 'dowhile', 'for'): return False
            for y in everything([t]):
                if y.k in LEAVE and effect or y.k == 'chain' and (effect or heap): return False
                if y.k == 'set':
                    if y.a[0].k == 'cell' and y.a[0].v.var in cells: return False
                    if y.a[0].k != 'cell' and (effect or heap): return False
                for z in y.a:
                    for n in nodes(z):
                        if n.k in ('call', 'pcall', 'icall', 'vcall', 'new', 'exchange', 'newarr') and (effect or heap): return False
                        if n.k in ('load', 'statics') and effect: return False
                        if n.k == 'cell' and (n.v.define and n.v.var in cells or n.v.var in touched): return False
        return False

    def constant(self, n):
        """Reading .Length of a local array, a field of a local struct or a readonly field cannot be changed by a call."""
        if n.k == 'statics': return True
        x = bare(n.a[0]) if n.k == 'load' and not n.v[1] else n
        if x.k == 'statics' and x.v[0] == 'def' and x.v != self.l.sig.owner and set(range(n.v[0], n.v[0] + n.v[2])) <= self.w.fixed(x.v): return True
        try: root, steps, _ = self.l.place(n)
        except Failure: return False
        return bool(steps) and steps[-1][0] == 'len' and len(steps) == 1 and hasattr(root, 'k') and root.k == 'cell'

    def unsettled(self, n):
        """Is there anything in it that code elsewhere may change?"""
        if n.k in ('load', 'statics') and self.constant(n) and not (n.k == 'load' and any(self.unsettled(x) for x in n.a if bare(x).k != 'cell')): return False
        return n.k in ('load', 'statics') or any(self.unsettled(x) for x in n.a)

    def touched(self, value):
        """Locals that evaluating this may change."""
        return {n.v.var for n in nodes(value) if n.k == 'cell' and n.v.define} | {n.a[0].v.var for n in nodes(value) if n.k in ('ref', 'addr') and n.a[0].k == 'cell'}

    def sink(self, statements):
        """A value that is read before the exit of a loop but only used after it is read after it."""
        for i in range(len(statements) - 2, -1, -1):
            s, t = statements[i], statements[i + 1]
            if s.k != 'set' or s.a[0].k != 'cell' or t.k != 'if' or t.v[1] or not ends(t.v[0]) or any(y.k == 'goto' for y in everything(t.v[0])) or s.a[0].v.var.param or effects(s.a[1]) or id(s.a[0]) in self.pointed: continue
            v = s.a[0].v.var
            later = {id(n) for y in everything(statements[i + 2:]) for x in y.a for n in nodes(x) if n.k == 'cell' and n.v.var is v}
            if not later or any(id(n) not in later for n in self.uses.get(v, ())) or effects(t.a[0]) and (any(n.k in ('load', 'statics') for n in nodes(s.a[1])) or self.touched(t.a[0]) & {n.v.var for n in nodes(s.a[1]) if n.k == 'cell'}): continue
            if any(id(y.a[0]) not in later for y in self.sets.get(v, ()) if y is not s): continue
            statements[i], statements[i + 1] = t, s
            self.changed = True
        return statements

    def again(self, statements):
        """while (true) { do { A } while (c); B } is while (true) { A; if (c) continue; B }"""
        for s in statements:
            if s.k not in ('while', 'dowhile') or not TRUE(s.a[0]) or not s.v or s.v[0].k != 'dowhile' or TRUE(s.v[0].a[0]): continue
            inner = s.v[0]
            if breaks(inner.v) or breaks(inner.v, 'continue') or any(y.k == 'label' for y in everything(inner.v)): continue
            s.k, s.v = 'while', inner.v + [N('if', inner.a, ([N('continue')], []))] + s.v[1:]
            self.changed = True
        return statements

    def put(self, use, value, t):
        x = clone(value) if value.k in PURE else value  # the statement it comes from goes away, and others know its nodes
        if x.k == 'cell':
            rows = self.uses.get(x.v.var, [])
            rows[:] = [use if n is x and use.v.size == use.v.var.size else n for n in rows]
            if id(x) in self.pointed: self.pointed.add(id(use))
        if use.v.size != use.v.var.size:  # one field of the value
            at = use.v.lo - use.v.var.lo
            hit = self.w.descend(t, at, use.v.size)
            use.k, use.a, use.v, use.c = 'part', [x], (t, hit[0], hit[1]), use.c
        else:
            keep = value.k in ('num', 'null') and t is not None
            try: steps = self.l.place(use)[1] if t and t[0] == 'def' and use.k == 'cell' and not keep and x.k not in PURE else ()
            except Failure: steps = ()
            if steps and all(s[0] == 'f' for s in steps):  # the only field of a struct is as big as the struct
                hit = self.w.descend(t, 0, use.v.size)
                path = tuple(s[1:] for s in steps)
                if hit and hit[0][:len(path)] == path or len(path) == 1: use.k, use.a, use.v, use.c = 'part', [x], (t, path, self.l.place(use)[2]), use.c
                else: steps = ()
            else: steps = ()
            if steps: pass
            elif keep: use.k, use.a, use.v = 'typed', [x], t
            else: use.k, use.a, use.v, use.c = x.k, x.a, x.v, x.c
        for m in (self.l.memo, self.l.places, self.l.chosen): m.clear()

    # ---- conditions -----------------------------------------------------------------------------
    def shapes(self, statements):
        out = []
        for s in statements:
            hit = nothing(s.a[0]) if s.k == 'if' else None
            if hit and hit[0].k == 'caught':  # there is an exception
                out += s.v[1 if hit[1] else 0]
                self.changed = True
                continue
            if s.k == 'if':
                then, other = s.v
                if not then and other: s.a[0], then, other = negate(self.l, s.a[0]), other, []; self.changed = True
                if then and other and s.a[0].k == 'un' and s.a[0].v == '!': s.a[0], then, other = s.a[0].a[0], other, then; self.changed = True
                s.v = (then, other)
                if len(then) == len(other) and then and not effects(s.a[0]) and all(self.equal(x, y) for x, y in zip(then, other)):
                    out += then; self.changed = True; continue
                if then and other and self.equal(then[-1], other[-1]):  # the same at the end of both
                    then, other, back = list(then), list(other), []
                    while then and other and self.equal(then[-1], other[-1]): back.insert(0, then.pop()); other.pop()
                    s.v = (then, other)
                    out.append(s)
                    out += back
                    self.changed = True
                    self.count()
                    continue
                if len(then) == len(other) == 1 and then[0].k == other[0].k == 'set' and then[0].a[0].k == 'cell' and same(then[0].a[0], other[0].a[0]):
                    a, b, t = then[0].a[1], other[0].a[1], then[0].a[0]
                    if a.k == b.k == 'num' and t.v.var.type == BOOL and bool(a.v) != bool(b.v):
                        out.append(N('set', [t, s.a[0] if a.v else negate(self.l, s.a[0])], None, 'bool')); self.changed = True; continue
                p = out[-1] if out else None
                hit = nothing(s.a[0])
                if hit and hit[0].k == 'cell':  # a cast lets null pass
                    good, none = (other, then) if hit[1] else (then, other)
                    y = bare(good[0].a[1]) if len(good) == 1 and good[0].k == 'set' and good[0].a[0].k == 'cell' else None
                    if y is not None and y.k == 'castclass' and same(bare(y.a[0]), hit[0]):
                        if len(none) == 1 and none[0].k == 'set' and same(none[0].a[0], good[0].a[0]) and bare(none[0].a[1]).k == 'null': out += good; self.changed = True; self.count(); continue
                        v = hit[0].v.var
                        if not none and p and p.k == 'set' and same(p.a[0], good[0].a[0]) and same(p.a[0], hit[0]) and not v.param:
                            out[-1] = N('set', [good[0].a[0], N('castclass', [p.a[1]], y.v, y.c)], None, s.c)
                            if len(self.sets.get(v, ())) == 2: v.type = y.v
                            for m in (self.l.memo, self.l.places, self.l.chosen): m.clear()
                            self.changed = True
                            self.count()
                            continue
                if len(then) == 1 and not other and p and p.k == 'set' and p.a[1].k == 'num' and p.a[0].k == 'cell' and p.a[0].v.var.type == BOOL and then[0].k == 'set' and same(p.a[0], then[0].a[0]) \
                        and not any(n.k == 'cell' and n.v.var is p.a[0].v.var for x in (s.a[0], then[0].a[1]) for n in nodes(x)):
                    c = s.a[0]  # t = false; if (a) t = b;
                    x = then[0].a[1]
                    value = N('bin', [negate(self.l, c), x], '||', 'bool') if p.a[1].v else N('bin', [c, x], '&&', 'bool')
                    if x.k == 'num' and bool(x.v) != bool(p.a[1].v): value = negate(self.l, c) if p.a[1].v else c
                    out[-1] = N('set', [p.a[0], value], None, 'bool')
                    self.changed = True
                    self.count()
                    continue
                if ends(then) and other:  # no else needed after a branch that leaves
                    s.v = (then, [])
                    out.append(s)
                    out += other
                    self.changed = True
                    continue
            out.append(s)
        return out

    def equal(self, a, b):
        return a.k == b.k and len(a.a) == len(b.a) and all(same(x, y) for x, y in zip(a.a, b.a)) and (a.v == b.v if a.k in ('goto', 'label', 'fault', 'do', 'set', 'return', 'break', 'continue') else False)

    # ---- structs --------------------------------------------------------------------------------
    def container(self, n):
        """(value type, offset of n's field in it, node base, offset of the container) for a field of a struct."""
        try: root, steps, t = self.l.place(n)
        except Failure: return None
        if not steps or steps[-1][0] != 'f' or t is None: return None
        owner = steps[-1][2]
        if not owner or not self.w.is_value(owner): return None
        row = next((r for r in self.w.layout(owner) if r[1] == steps[-1][1]), None)
        if row is None: return None
        return owner, row[0], row[2]

    def fields(self, statements):
        """v.x = a; v.y = b; v.z = c; becomes one assignment."""
        i = 0
        while i < len(statements):
            s = statements[i]
            if s.k == 'set' and s.a[0].k in ('cell', 'load'):
                p = statements[i - 1] if i else None  # copies in blocks of 16 bytes may overlap
                if p and p.k == 'set' and s.v == p.v and same(p.a[0], s.a[0]) and same(p.a[1], s.a[1]) and not effects(s.a[1]) and not effects(s.a[0]) and s.a[1].k in ('cell', 'load', 'num'):
                    if not (s.a[0].k == 'cell' and any(n.k == 'cell' and n.v.var is s.a[0].v.var for n in nodes(s.a[1]))):
                        del statements[i]
                        self.changed = True
                        i = max(i - 8, 0)
                        continue
                first = self.container(s.a[0])
                if first:
                    owner, at, _ = first
                    rows = self.w.layout(owner)
                    n = len(rows)
                    group = statements[i:i + n]
                    if len(group) == n and self.whole(group, owner, at, rows):
                        statements[i:i + n] = [self.joined(group, owner, at, rows)]
                        for m in (self.l.memo, self.l.places, self.l.chosen): m.clear()
                        self.changed = True
                        i = max(i - n, 0)
                        continue
            i += 1
        return statements

    def direct(self):
        """Reading what a pointer to a struct points to is the struct itself, once the pointer has become the struct."""
        def walk(n):
            n.a = [walk(x) for x in n.a]
            if n.k == 'load' and n.v[0] == 0 and not n.v[1] and n.a[0].k in ('load', 'cell'):
                x = n.a[0]
                size = x.v.size if x.k == 'cell' else x.v[2]
                t = self.l.typ(x) if size == n.v[2] else None
                if t and t[0] != 'ptr' and self.w.is_value(t) and self.w.layout(t) and self.w.size(t) == size:
                    self.changed = True
                    return x
            return n
        for s in everything(self.l.body): s.a = [walk(x) for x in s.a]

    def outer(self, n):
        """(the biggest struct this is a part of, its type, offset of the part in it)"""
        return next(iter(self.levels(n)), None)

    def levels(self, n):
        """The same for all the structs around a place, the biggest one first."""
        at, owner, out = 0, None, []
        for _ in range(8):
            p = self.container(n)
            if not p: break
            owner, size = p[0], self.w.size(p[0])
            n = self.lift_up(n, p[1], size, owner, self.w.native.ctype(owner).lstrip('='))
            at += p[1]
            out.insert(0, (n, owner, at))
        return out

    def steady(self, n):
        """Does reading this give the same whatever is stored in objects?"""
        for x in nodes(n):
            if x.k == 'load':
                root = bare(x.a[0])
                if x.v[1] or root.k != 'cell' or not root.v.var.param or not root.v.var.type or not self.w.is_value(root.v.var.type) and root.v.var.type[0] != 'ptr' or root.v.var.param == next(iter(self.l.param), None) or root.v.var.type[0] == 'ptr' and root.v.var in self.sets: return False
            elif x.k == 'statics' or x.k in ('call', 'icall', 'pcall', 'vcall', 'new'): return False
        return True

    def beside(self, a, size, b):
        """Are these two fields of the same object that do not overlap?"""
        return a.k == b.k == 'load' and not a.v[1] and not b.v[1] and same(a.a[0], b.a[0]) and (a.v[0] + size <= b.v[0] or b.v[0] + b.v[2] <= a.v[0])

    def filled(self, statements):
        """An array that gets all its elements right after it was made: new T[] { a, b, c }."""
        i = 0
        while i < len(statements):
            s, i = statements[i], i + 1
            if s.k != 'set' or s.v == 'ref' or s.a[0].k != 'cell' or s.a[0].v.size != 8 or strip_numbers(s.a[1]).k != 'newarr': continue
            new, v = strip_numbers(s.a[1]), s.a[0].v.var
            count, t = strip_numbers(new.a[0]), new.v[1]
            size = self.w.size(t) if self.w.is_value(t) else 8
            if count.k != 'num' or len(new.a) != 1 or not 0 < int(count.v) <= len(statements) - i: continue
            rows = statements[i:i + int(count.v)]
            if not all(x.k == 'set' and x.v != 'ref' and x.a[0].k == 'load' and self.element(x.a[0], size) == n and bare(x.a[0].a[0]).k == 'cell' and bare(x.a[0].a[0]).v.var is v
                       and not any(y.k == 'cell' and y.v.var is v for y in nodes(x.a[1])) for n, x in enumerate(rows)): continue
            new.a += [N('typed', [x.a[1]], t, self.w.native.ctype(t).lstrip('=')) for x in rows]
            del statements[i:i + len(rows)]
            self.changed = True
        return statements

    def element(self, n, size):
        """Which element of an array this is, when that is a fixed number."""
        at, by = n.v[0] - 0x20, 0
        if n.v[2] != size or len(n.a) > 2: return None
        if len(n.a) == 2:
            x = strip_numbers(n.a[1])
            if x.k != 'num': return None
            by = int(x.v) * n.v[1][0]
        return (at + by) // size if not (at + by) % size else None

    def assembled(self, statements):
        """All the fields of a struct, set one after the other in any order and with other things in between, are one value."""
        for i, s in enumerate(statements):
            if s.k != 'set' or s.v == 'ref' or s.a[0].k not in ('cell', 'load') or effects(s.a[1]) or effects(s.a[0]): continue
            if any(self.together(statements, i, first) for first in self.levels(s.a[0]) if len(self.w.layout(first[1])) > 1): return self.assembled(statements)
        return statements

    def together(self, statements, i, first):
        """Tries it for one of the structs around the first place."""
        place, owner, _ = first
        local = place.k == 'cell'
        home, size = self.base(place, 0), self.w.size(owner)
        inside = lambda n: n.k == place.k and (n.v.var is place.v.var and n.v.lo < place.v.lo + size and place.v.lo < n.v.lo + n.v.size if local else True)
        values, mine, given, last = {}, [], {}, i
        for j in range(i, min(i + 40, len(statements))):
            t = statements[j]
            if t.k not in ('set', 'do') or t.v == 'ref': break
            if t.k == 'do' or effects(t.a[1]) or effects(t.a[0]):  # code that knows nothing of this struct cannot change it either
                there = {n.v.var for x in t.a for n in nodes(x) if n.k == 'cell'}
                if not local or place.v.var in there: break
                if t.k == 'set' and (t.a[0].k != 'cell' or t.a[0].v.size != t.a[0].v.var.size): break
                touched = {n.a[0].v.var for x in t.a for n in nodes(x) if n.k in ('ref', 'addr') and n.a[0].k == 'cell'} | ({t.a[0].v.var} if t.k == 'set' else set())
                if any(n.k not in ('cell', 'num', 'null', 'zero', 'cast', 'typed', 'conv', 'bin', 'sub') or n.k == 'cell' and n.v.var in touched for y in values.values() for n in nodes(y)): break
                given = {v: y for v, y in given.items() if all(n.k in ('num', 'null', 'zero', 'cast', 'typed', 'conv') or n.k == 'cell' and n.v.var not in touched for n in nodes(y))}
                continue
            x = next((x for x in self.levels(t.a[0]) if x[1] == owner and self.alike(home, self.base(x[0], 0))), None) if t.a[0].k in ('cell', 'load') else None
            cells = {n.v.var for n in nodes(t.a[1]) if n.k == 'cell'}
            if x:
                width = t.a[0].v.size if t.a[0].k == 'cell' else t.a[0].v[2]
                if any(a < x[2] + width and x[2] < a + b for a, b in values): break
                if local and place.v.var in cells or not local and not all(self.steady(n) for n in t.a[1:]) and values: break
                values[x[2], width] = t.a[1]
                mine.append(j)
                last = j
            elif t.a[0].k == 'cell' and t.a[0].v.size == t.a[0].v.var.size and not (local and t.a[0].v.var is place.v.var):
                v = t.a[0].v.var
                if any(n.k == 'cell' and n.v.var is v for y in list(values.values()) + list(place.a) for n in nodes(y)) or v in given: break
                if local and place.v.var in cells or not local and not self.steady(t.a[1]): break
                if len(self.sets.get(v, ())) == 1 and len(self.uses.get(v, ())) == 1: given[v] = t.a[1]
            elif not local and self.beside(place, size, t.a[0]) and all(self.steady(y) for y in (t.a[1], *values.values())): continue
            else: break
        clear = local and getattr(place.v.var, 'zeroed', False) and place.v.var.size == size and len(self.sets.get(place.v.var, ())) == len(mine)  # what is not set stays zero
        if len(mine) < (1 if clear and values else 2) or len(values) == 1 and (0, size) in values: return False
        def value(n):
            y = n
            while y.k in ('cast', 'typed'): y = y.a[0]
            return clone(given[y.v.var]) if y.k == 'cell' and y.v.var in given and y.v.size == y.v.var.size else n
        def build(t, at):
            rows = self.w.layout(t)
            out = []
            for r in rows:
                width = self.w.size(r[2]) if self.w.is_value(r[2]) else 8
                if (at + r[0], width) in values: out.append(value(values[at + r[0], width]))
                elif self.w.is_value(r[2]) and self.w.layout(r[2]):
                    x = build(r[2], at + r[0])
                    if x is None: return None
                    out.append(x)
                elif clear: out.append(N('num', [], 0.0, 'float' if r[2] == FLOAT else 'double') if r[2] in (FLOAT, ('prim', 13)) else N('zero', [], width, self.w.native.ctype(r[2]).lstrip('=')))
                else: return None
            return self.unmade(N('make', out, t, self.w.native.ctype(t).lstrip('=')))
        whole = build(owner, 0)
        c = self.w.native.ctype(owner).lstrip('=')
        if whole is None and local and place.v.var not in getattr(self, 'odd', ()):  # the fields nobody needs were not copied
            v = place.v.var
            if v.size == size and len(self.sets.get(v, ())) == len(mine) and not getattr(v, 'zeroed', False) and len(mine) * 2 >= len(self.w.layout(owner)):
                parts = []
                for (at, width), n in values.items():
                    y = value(n)
                    while y.k in ('cast', 'typed'): y = y.a[0]
                    p = self.outer(y) if y.k in ('cell', 'load') else None
                    parts.append(p if p and p[1] == owner and p[2] == at else None)
                if all(parts) and all(self.alike(self.base(parts[0][0], 0), self.base(p[0], 0)) for p in parts): whole = parts[0][0]
        if whole is None: return False
        if whole.k == 'make' and all(self.empty(x) for x in whole.a): whole = N('zero', [], size, c)
        new = N('set', [place, whole], None, c)
        statements[last] = new
        gone = {id(statements[j]) for j in mine if j != last}
        statements[:] = [t for t in statements if id(t) not in gone]
        for m in (self.l.memo, self.l.places, self.l.chosen): m.clear()
        self.changed = True
        self.count()
        return True

    def base(self, n, at):
        """Identity of the struct that has n at offset 'at'."""
        if n.k == 'cell': return ('cell', n.v.var, n.v.lo - at)
        return ('load', n, n.v[0] - at, n.v[1])

    def alike(self, a, b):
        if a[0] != b[0]: return False
        if a[0] == 'cell': return a[1] is b[1] and a[2] == b[2]
        return a[2:] == b[2:] and all(same(x, y) for x, y in zip(a[1].a, b[1].a))

    def whole(self, group, owner, at, rows):
        home, seen = self.base(group[0].a[0], at), set()
        for k, s in enumerate(group):
            if s.k != 'set' or s.a[0].k not in ('cell', 'load'): return False
            c = self.container(s.a[0])
            if not c or c[0] != owner or not self.alike(home, self.base(s.a[0], c[1])) or c[1] in seen: return False
            seen.add(c[1])
            if effects(s.a[1]) and (k != [r[0] for r in rows].index(c[1])): return False
            if home[0] == 'cell' and any(n.k == 'cell' and n.v.var is home[1] for n in nodes(s.a[1])): return False
            if home[0] == 'load':
                if effects(s.a[1]) and k: return False
                for n in nodes(s.a[1]):
                    if n.k == 'load' and n.v[1] == home[3] and home[2] <= n.v[0] < home[2] + self.w.size(owner) and k:
                        if any(p.a[0].v[0] < n.v[0] + n.v[2] and n.v[0] < p.a[0].v[0] + p.a[0].v[2] for p in group[:k]): return False  # reads what was just stored
        return len(seen) == len(rows)

    def joined(self, group, owner, at, rows):
        size, c = self.w.size(owner), self.w.native.ctype(owner).lstrip('=')
        target, values = self.lift_up(group[0].a[0], at, size, owner, c), {}
        for s in group: values[self.container(s.a[0])[1]] = s.a[1]
        items = [values[r[0]] for r in rows]
        if len(rows) == 1:  # a struct around one value
            x = items[0]
            if self.l.typ(x) == owner: return N('set', [target, x], None, c)
            if x.k == 'part' and x.v[0] == owner and len(x.v[1]) == 1: return N('set', [target, x.a[0]], None, c)
            if x.k in ('cell', 'load') and self.l.outermost(x) == owner: return N('set', [target, N('typed', [x], owner)], None, c)
        if all(x.k in ('cell', 'load') for x in items):
            places = [self.container(x) for x in items]
            if all(p and p[0] == owner and p[1] == r[0] for p, r in zip(places, rows)):
                home = self.base(items[0], places[0][1])
                if all(self.alike(home, self.base(x, p[1])) for x, p in zip(items, places)): return N('set', [target, self.lift_up(items[0], places[0][1], size, owner, c)], None, c)
        if all(x.k == 'num' and not x.v or x.k in ('null', 'zero') for x in items): return N('set', [target, N('zero', [], size, c)], None, c)
        return N('set', [target, N('make', items, owner, c)], None, c)

    def remake(self):
        """new Vector3(v.x, v.y, v.z) is v."""
        def change(n):
            n.a = [change(x) for x in n.a]
            return self.unmade(n)
        for s in everything(self.l.body): s.a = [change(x) for x in s.a]

    def unmade(self, n):
        if n.k == 'bin' and n.v in ('==', '!=') and n.a[0].k == 'cast' and self.falsy(n.a[1]):  # (byte)flag != 0
            x = n.a[0]
            while x.k == 'cast': x = x.a[0]
            if x.k in ('cell', 'load', 'call', 'bin', 'un') and self.l.typ(x) == BOOL:
                self.changed = True
                return negate(self.l, x) if n.v == '==' else x
        if n.k == 'make' and len(n.a) == 1:  # a struct around one value
            x = bare(n.a[0])
            if x.k == 'part' and x.v[0] == n.v and len(x.v[1]) == 1: x = x.a[0]
            elif self.l.typ(x) != n.v:
                p = self.container(x) if x.k in ('cell', 'load') else None
                if not p or p[0] != n.v: return n
                x = self.lift_up(x, p[1], self.w.size(n.v), n.v, self.w.native.ctype(n.v).lstrip('='))
                for m in (self.l.memo, self.l.places, self.l.chosen): m.clear()
            self.changed = True
            return x
        if n.k != 'make' or len(n.a) < 2 or not n.v or n.v[0] != 'def': return n
        if len(self.w.layout(n.v)) != len(n.a): return n
        r = self.vector(n.v, n.a)
        if r is None: return n
        self.changed = True
        for m in (self.l.memo, self.l.places, self.l.chosen): m.clear()
        return r

    def vector(self, t, parts):
        """What all the fields of a struct are taken from; for vectors also calculations: (a.x * k, a.y * k, a.z * k) is a * k."""
        w, rows = self.w, self.w.layout(t)
        items, c = [self.uncast(x, r[2]) for x, r in zip(parts, rows)], w.native.ctype(t).lstrip('=')
        if all(x.k in ('cell', 'load') for x in items):
            places = [self.container(x) for x in items]
            if not all(p and p[0] == t and p[1] == r[0] for p, r in zip(places, rows)): return None
            home = self.base(items[0], places[0][1])
            if not all(self.alike(home, self.base(x, p[1])) for x, p in zip(items, places)): return None
            return self.lift_up(items[0], places[0][1], w.size(t), t, c)
        if t[0] != 'def' or w.p.full_name(t[1]) not in VECTORS or any(x.k != items[0].k or x.k not in ('bin', 'un') or x.v != items[0].v for x in items): return None
        op, left = items[0].v, [x.a[0] for x in items]
        if items[0].k == 'un':
            a = self.vector(t, left) if op == '-' and self.operator(t, 'op_UnaryNegation', (t,)) else None
            return a and N('vec', [a], ('-', t, 'v'), c)
        if op not in '+-*/': return None
        name, right = {'+': 'op_Addition', '-': 'op_Subtraction', '*': 'op_Multiply', '/': 'op_Division'}[op], [x.a[1] for x in items]
        if op in '+-':
            a = self.vector(t, left) if self.operator(t, name, (t, t)) else None
            b = a and self.vector(t, right)
            return b and N('vec', [a, b], (op, t, 'vv'), c)
        def one(xs): return all(same(xs[0], x) for x in xs[1:]) and not effects(xs[0]) and (xs[0].k == 'num' or self.l.typ(xs[0]) == FLOAT)
        after, before = self.operator(t, name, (t, FLOAT)), op == '*' and self.operator(t, name, (FLOAT, t))
        if one(right) and (after or before):
            a = self.vector(t, left)
            if a: return N('vec', [a, right[0]], (op, t, 'vs'), c) if after else N('vec', [right[0], a], (op, t, 'sv'), c)
        if op == '*' and one(left) and (after or before):
            b = self.vector(t, right)
            if b: return N('vec', [left[0], b], (op, t, 'sv'), c) if before else N('vec', [b, left[0]], (op, t, 'vs'), c)
        return None

    def angles(self):
        """Compilers turn degrees into radians long before they are used: a local that only says how something is turned keeps the degrees."""
        used = {id(n.a[0]) for s in everything(self.l.body) for x in s.a for n in nodes(x) if n.k == 'call' and n.a and n.v.name.endswith('Internal_FromEulerRad')}
        for v, rows in list(self.sets.items()) if used else ():
            uses, x = self.uses.get(v, ()), rows[0].a[1]
            if len(rows) != 1 or not uses or any(id(u) not in used or u.v.size != v.size for u in uses) or rows[0].v == 'ref' or rows[0].a[0].v.size != v.size: continue
            if x.k == 'vec': t, y = x.v[1], times(x, RADIANS)
            elif x.k == 'make':
                t, parts = x.v, [degrees(y) for y in x.a]
                y = None if any(p is None for p in parts) else N('make', parts, t, x.c)
            else: continue
            if y is None or not self.operator(t, 'op_Multiply', (t, FLOAT)): continue
            rows[0].a[1], self.changed = y, True
            for u in uses:
                inner = clone(u)
                u.k, u.a, u.v = 'vec', [inner, N('num', [], RADIANS, 'float')], ('*', t, 'vs')

    def operator(self, t, name, kinds):
        """Does the class have this operator? What no code of the game used is not there any more."""
        d, m = self.w.m.types[t[1]], self.w.m
        return any(m.string(m.methods[i].name) == name and tuple(p[0] for p in self.l.names.signature(i, t[2]).params) == kinds for i in range(d.methodStart, d.methodStart + d.methodCount))

    def uncast(self, x, t):
        """A place without the casts around it that change nothing."""
        y = x
        while y.k == 'cast': y = y.a[0]
        return y if y.k in ('cell', 'load') and (y is x or self.l.place_type(y) == t) else x

    def regroup(self):
        """Locals that always hold the fields of one struct together are that struct."""
        def leaves(n, t, at=0):
            """[(offset, local)] when a 'make' is made of nothing but locals"""
            rows, out = self.w.layout(t), []
            if len(rows) != len(n.a): return None
            for x, r in zip(n.a, rows):
                y = x
                while y.k == 'cast': y = y.a[0]
                if y.k == 'make' and y.v == r[2]:
                    inner = leaves(y, r[2], at + r[0])
                    if not inner: return None
                    out += inner
                elif y.k == 'cell' and y.v.lo == y.v.var.lo and y.v.size == y.v.var.size == self.w.size(r[2]) and not y.v.var.param: out.append((at + r[0], y.v.var))
                else: return None
            return out
        found = {}
        def look(n):
            if n.k == 'make' and n.v and n.v[0] == 'def':
                rows = leaves(n, n.v)
                if rows and len({v for _, v in rows}) == len(rows) > 1:
                    found.setdefault((n.v, tuple(rows)), []).append(n)
                    return
            for x in n.a: look(x)
        for s in everything(self.l.body):
            for x in s.a: look(x)
        for (owner, rows), uses in found.items():
            mine = [v for _, v in rows]
            if any(not self.sets.get(v) or len(self.sets[v]) != len(self.sets[mine[0]]) or any(id(n) in self.pointed for n in self.uses[v]) for v in mine): continue
            groups = []
            def collect(statements):
                for s in statements:
                    for x in lists(s): collect(x)
                i = 0
                while i < len(statements):
                    if statements[i].k == 'set' and statements[i].a[0].k == 'cell' and statements[i].a[0].v.var in mine: groups.append((statements, i)); i += len(mine)
                    else: i += 1
            collect(self.l.body)
            def good(statements, i):
                part = statements[i:i + len(mine)]
                if len(part) < len(mine) or any(s.k != 'set' or s.a[0].k != 'cell' or s.a[0].v.size != s.a[0].v.var.size for s in part) or {id(s.a[0].v.var) for s in part} != {id(v) for v in mine}: return False
                return not any(n.k == 'cell' and n.v.var in mine for s in part for n in nodes(s.a[1])) and (len([s for s in part if effects(s.a[1])]) < 1)
            if len(groups) != len(self.sets[mine[0]]) or not all(good(*g) for g in groups): continue
            size, c = self.w.size(owner), self.w.native.ctype(owner).lstrip('=')
            v = Var('%%each%d' % len(self.l.flow.vars), 0, size)
            v.type, v.made = owner, True
            self.l.flow.vars.append(v)
            def cell(at=0, size=size, agg=owner, c=c):
                a = Access(v.store, at, size, agg, None, None, c)
                a.var = v
                return N('cell', [], a, c)
            model = clone(uses[0])
            def build(n, values):
                y = n
                while y.k == 'cast': y = y.a[0]
                return values[y.v.var] if y.k == 'cell' else N('make', [build(x, values) for x in y.a], y.v, y.c)
            for statements, i in sorted(groups, key=lambda g: -g[1]):
                part = statements[i:i + len(mine)]
                statements[i:i + len(mine)] = [N('set', [cell(), build(model, {s.a[0].v.var: s.a[1] for s in part})], None, c)]
            for n in uses:
                new = cell()
                n.k, n.a, n.v, n.c = new.k, new.a, new.v, new.c
            self.count()
            for at, x in rows:
                for n in self.uses.get(x, ()):
                    new = cell(at + n.v.lo - x.lo, n.v.size, n.v.agg, n.c)
                    n.v = new.v
            for m in (self.l.memo, self.l.places, self.l.chosen): m.clear()
            self.count()
            self.changed = True
            return

    def lift_up(self, n, at, size, owner, c):
        if n.k == 'cell':
            a = Access(n.v.store, n.v.lo - at, size, owner, n.v.use, n.v.define, c)
            a.var = n.v.var
            return N('cell', [], a, c)
        return N('load', n.a, (n.v[0] - at, n.v[1], size), c)

    # ---- library code that compilers paste into its callers ---------------------------------------
    def member(self, n, name):
        """The list whose private field this is, or None."""
        n = bare(n)
        if n.k != 'load': return None
        try: root, steps, _ = self.l.place(n)
        except Failure: return None
        if len(steps) != 1 or steps[0][0] != 'f' or steps[0][1] != name or not steps[0][2] or steps[0][2][0] != 'def' or steps[0][2][1] != self.w.by_name.get('System.Collections.Generic.List`1'): return None
        return n.a[0]

    def library(self, name, owner, args):
        d = self.w.m.types[owner[1]]
        index = next(i for i in range(d.methodStart, d.methodStart + d.methodCount) if self.w.m.string(self.w.m.methods[i].name) == name)
        return N('call', args, Function(name, 'void', [], [(index, owner[2], ())]), 'void')

    def handles(self, statements):
        """The test of ResourceHandle.IsValid, which compares the upper half of a number with two static ones."""
        for i, s in enumerate(statements[:-1]):
            t = statements[i + 1]
            if s.k != 'set' or t.k != 'if' or s.a[0].k != 'cell' or s.a[1].k != 'bin' or s.a[1].v != '&' or s.a[1].a[1].k != 'num' or s.a[1].a[1].v != 0xFFFF0000: continue
            v, x = s.a[0], self.uncast(s.a[1].a[0], None)
            place = self.container(x) if x.k in ('cell', 'load') else None
            if not place or self.w.p.full_name(place[0][1]) != 'UnityEngine.Rendering.RenderGraphModule.ResourceHandle': continue
            tests, results, rest = [], [], [t]
            while len(rest) == 1 and rest[0].k == 'if':
                c = rest[0].a[0]
                if c.k != 'bin' or c.v != '==' or not same(bare(c.a[0]), v) or len(rest[0].v[0]) != 1: break
                tests.append(bare(c.a[1]))
                results.append(rest[0].v[0][0])
                rest = rest[0].v[1]
            else:
                if len(rest) != 1: continue
                results.append(rest[0])
            if len(tests) != 2 or len(results) == 2 and len(rest) == 1: results.append(rest[0]) if len(results) == 2 else None
            if len(tests) != 2 or len(results) != 3 or any(r.k != 'set' or r.a[0].k != 'cell' or not same(r.a[0], results[0].a[0]) for r in results): continue
            last = results[2].a[1]
            while last.k == 'cast': last = last.a[0]
            if not self.falsy(tests[0]) or not self.falsy(results[0].a[1]) or self.falsy(results[1].a[1]) or last.k != 'bin' or last.v != '==' or not same(bare(last.a[0]), v): continue
            names = [self.l.place(n)[1] for n in (tests[1], bare(last.a[1])) if n.k == 'load' and n.a[0].k == 'statics']
            if [n[-1][1] for n in names if n] != ['s_CurrentValidBit', 's_SharedResourceValidBit']: continue
            owner, at = place[0], place[1]
            whole = self.lift_up(x, at, self.w.size(owner), owner, self.w.native.ctype(owner).lstrip('='))
            outer = self.container(whole)
            if outer and self.has(outer[0], 'IsValid'):
                owner = outer[0]
                whole = self.lift_up(whole, outer[1], self.w.size(owner), owner, self.w.native.ctype(owner).lstrip('='))
            if not self.has(owner, 'IsValid'): continue
            call = self.library('IsValid', owner, [N('ref', [whole], None, 'void*')])
            call.v.returns = call.c = 'bool'
            r = results[0].a[0]
            statements[i + 1] = N('set', [r, call], None, 'bool')
            if all(y.k == 'set' and (y in results or y is statements[i + 1]) for y in self.sets.get(r.v.var, ())): r.v.var.type = BOOL
            for m in (self.l.memo, self.l.places, self.l.chosen): m.clear()
            self.changed = True
            self.count()
        return statements

    def falsy(self, n):
        while n.k in ('cast', 'typed'): n = n.a[0]
        return n.k in ('null', 'zero') or n.k == 'num' and not n.v

    def has(self, owner, name):
        d = self.w.m.types[owner[1]]
        return any(self.w.m.string(self.w.m.methods[i].name) == name for i in range(d.methodStart, d.methodStart + d.methodCount))

    def collections(self, statements):
        """List.Add and List.Clear."""
        out, rows = [], list(statements)
        while rows:
            s = rows.pop(0)
            made = self.added(s, out) or self.cleared(s, out)
            if not made and s.k == 'if' and not s.v[1] and len(s.v[0]) > 1 and s.v[0][-1].k in LEAVE and rows:  # if (…) { …; return; } …
                for k in range(1, min(3, len(rows)) + 1):
                    made = self.added(N('if', s.a, (s.v[0][:-1], rows[:k])), out)
                    if made and self.meets(s.v[0][-1], rows[k:], statements): del rows[:k]; break
                    made = None
            if made:
                home, call, drop = made
                at = next((i for i in range(len(out) - 1, -1, -1) if out[i].k == 'set' and self.member(out[i].a[0], '_version') is not None and same(self.member(out[i].a[0], '_version'), home)), None)
                if at is not None:
                    del out[at]
                    if drop: rows[:0] = drop
                    s = N('do', [call])
                    self.changed = True
                    for m in (self.l.memo, self.l.places, self.l.chosen): m.clear()
            elif s.k == 'if' and not s.v[1] and len(s.v[0]) == 1 and out and out[-1].k == 'do' and getattr(out[-1], 'c', '') == 'clear' and self.emptied(s, out[-1].a[0].a[0]): self.changed = True; continue
            elif s.k == 'if' and not s.v[1] and len(s.v[0]) == 1 and s.v[0][0].k in LEAVE and rows and out and out[-1].k == 'do' and getattr(out[-1], 'c', '') == 'clear' and self.emptied(N('if', s.a, (rows[:1], [])), out[-1].a[0].a[0]) and self.meets(s.v[0][0], rows[1:], statements):
                del rows[0]
                self.changed = True
                continue
            if made and s.k == 'do' and made[1].v.name == 'Clear': s.c = 'clear'
            out.append(s)
        return out

    def meets(self, leave, rest, statements):
        """Is leaving here the same as going on with the rest?"""
        if not rest and leave.k == 'return': rest = self.follow(self.l.body, statements)[:1]
        if rest: return rest[0].k == leave.k and rest[0].v == leave.v and len(rest[0].a) == len(leave.a) and all(same(a, b) for a, b in zip(rest[0].a, leave.a))
        return leave.k == 'return' and not leave.a and statements is self.l.body or leave.k == 'continue' and any(y.k in ('while',) and y.v is statements for y in everything(self.l.body)) or leave.k == 'return' and not leave.a and self.last(self.l.body, statements)

    def follow(self, body, statements, after=()):
        """The statements that come after the end of these."""
        if body is statements: return list(after)
        for i, s in enumerate(body):
            if s.k in ('if', 'block'):
                for x in lists(s):
                    r = self.follow(x, statements, body[i + 1:] or after)
                    if r is not None: return r
            elif any(self.follow(x, statements) is not None for x in lists(s)): return []
        return None

    def last(self, body, statements):
        """Does the function end when these statements end?"""
        if body is statements: return True
        n = len(body) - (bool(body) and body[-1].k == 'return' and not body[-1].a)
        return n > 0 and body[n - 1].k == 'if' and any(self.last(x, statements) for x in body[n - 1].v)

    def listing(self, home):
        t = self.l.typ(home)
        while t and t[0] == 'def' and t[1] != self.w.by_name['System.Collections.Generic.List`1']: t = self.w.parent(t)
        return t

    def resolved(self, n, before):
        """The expression with the temporary names in it replaced by what they stand for."""
        given = {}
        for s in reversed(before[-8:]):
            if s.k != 'set' or effects(s.a[1]): break
            if s.a[0].k == 'cell' and len(self.sets.get(s.a[0].v.var, ())) == 1 and s.a[0].v.size == s.a[0].v.var.size: given[s.a[0].v.var] = s.a[1]
        def change(x):
            if x.k == 'cell' and x.v.var in given and x.v.size == x.v.var.size: return change(clone(given[x.v.var]))
            x.a = [change(y) for y in x.a]
            return self.unmade(x)
        was = self.changed
        out = change(clone(n))
        self.changed = was
        return out

    def added(self, s, before=()):
        """if (size < items.Length) { _size = size + 1; items[size] = x; } else AddWithResize(x);"""
        if s.k != 'if' or not s.v[0] or not s.v[1]: return None
        for fast, slow in (s.v, s.v[::-1]):
            last, rest = next((y for y in slow if y.k == 'do' and y.a[0].k == 'call' and 'AddWithResize' in y.a[0].v.name), slow[-1]), []
            if len(slow) > 1:  # other statements got in between
                rest = [y for y in slow if y is not last]
                ours = [y for y in fast if any(self.equal(x, y) for x in rest)]
                if len(ours) != len(rest) or slow[0] is not last or any(y.k != 'set' or y.a[0].k != 'cell' or effects(y.a[1]) for y in ours): continue
                new = {y.a[0].v.var for y in ours}
                fast = [y for y in fast if y not in ours]
                if any(n.k == 'cell' and n.v.var in new for y in fast + [last] for x in y.a for n in nodes(x)): continue
            if last.k != 'do' or last.a[0].k != 'call' or last.a[0].v.name.split('$$')[-1].split('__')[-1] != 'AddWithResize' or len(last.a[0].a) < 2: continue
            home, x = last.a[0].a[:2]
            sizes = [y for y in fast if y.k == 'set' and self.member(y.a[0], '_size') is not None and same(bare(self.member(y.a[0], '_size')), bare(home))]
            others = [y for y in fast if y not in sizes]
            if len(sizes) != 1 or len(others) != 1 or others[0].k != 'set' or others[0].a[0].k != 'load' or len(others[0].a[0].a) != 2: continue
            y = bare(x)
            y = y.a[0] if y.k in ('ref', 'addr') else y
            z = others[0].a[1]
            if not same(y, bare(z)) and not same(x, z) and not (y.k == 'zero' and bare(z).k == 'zero'):
                y, z = self.resolved(y, before), self.resolved(bare(z), before)
                if effects(y) or not same(y, z): continue
                x = y
            t = self.listing(home)
            if t is None: continue
            return home, self.library('Add', t, [home, x]), rest
        return None

    def cleared(self, s, before):
        if s.k != 'set' or self.member(s.a[0], '_size') is None or bare(s.a[1]).k != 'num' or bare(s.a[1]).v: return None
        home = self.member(s.a[0], '_size')
        t = self.listing(home)
        return (home, self.library('Clear', t, [home]), None) if t else None

    def emptied(self, s, home):
        """if (size > 0) Array.Clear(_items, 0, size);"""
        x = s.v[0][0]
        if x.k != 'do' or x.a[0].k != 'call' or not x.a[0].v.name.endswith('Clear') or len(x.a[0].a) < 3: return False
        got = self.member(x.a[0].a[0], '_items')
        return got is not None and same(bare(got), bare(home))

    # ---- foreach --------------------------------------------------------------------------------
    def calls(self, n, name, v=None):
        """Is this a call of a method with this name (on this local)?"""
        n = bare(n)
        if n.k != 'call': return False
        try: sig, args = self.l.target(n)
        except Failure: return False
        if sig.static or sig.name.rsplit('.', 1)[-1] != name: return False
        if v is None: return True
        x = bare(args[0])
        x = x.a[0] if x.k in ('ref', 'addr') else x
        while x.k in ('castclass', 'as') or x.k == 'cast': x = x.a[0]
        return x.k == 'cell' and x.v.var is v

    def disposal(self, statements, i, v, struct):
        """How many statements from here on only dispose of the enumerator."""
        s = statements[i] if i < len(statements) else None
        if s is None: return 0
        if struct: return int(s.k == 'do' and self.calls(s.a[0], 'Dispose', v))
        def tested(s, w):
            c = s.a[0] if s.k == 'if' and not s.v[1] and len(s.v[0]) == 1 and s.v[0][0].k == 'do' else None
            return c is not None and self.calls(s.v[0][0].a[0], 'Dispose', w) and {n.v.var for n in nodes(c) if n.k == 'cell'} == {w} and not effects(c)
        if tested(s, v): return 1
        x = bare(s.a[1]) if s.k == 'set' and s.a[0].k == 'cell' else None
        if x is not None and x.k == 'as' and bare(x.a[0]).k == 'cell' and bare(x.a[0]).v.var is v and i + 1 < len(statements):
            if tested(statements[i + 1], s.a[0].v.var): return 2
            if self.passed(statements, i + 1, s.a[0].v.var): return 3
        return 2 if self.passed(statements, i, v) else 0

    def passed(self, statements, i, w):
        """if (w is null) return; w.Dispose(); return;"""
        if i + 1 >= len(statements): return False
        s, t = statements[i], statements[i + 1]
        if s.k != 'if' or s.v[1] or len(s.v[0]) != 1 or t.k != 'do' or not self.calls(t.a[0], 'Dispose', w): return False
        hit = nothing(s.a[0])
        return bool(hit) and hit[1] and hit[0].k == 'cell' and hit[0].v.var is w and self.meets(s.v[0][0], statements[i + 2:], statements)

    # ---- finally --------------------------------------------------------------------------------
    def matching(self, a, b, pairs):
        """Do two lists of statements do the same, except for locals only they use? Notes which local stands for which."""
        def node(x, y):
            if x.k == 'cast' and y.k != 'cast': return node(x.a[0], y)
            if y.k == 'cast' and x.k != 'cast': return node(x, y.a[0])
            if x.k != y.k or len(x.a) != len(y.a): return False
            if x.k == 'cell':
                p, q = x.v.var, y.v.var
                if (x.v.size, x.v.lo - p.lo) != (y.v.size, y.v.lo - q.lo): return False
                if p is not q and pairs.setdefault(p, q) is not q: return False
            elif x.v != y.v and not (x.k == 'call' and type(x.v) is type(y.v) and str(x.v) == str(y.v) and getattr(x.v, 'args', None) == getattr(y.v, 'args', None)): return False
            return all(node(m, n) for m, n in zip(x.a, y.a))
        if len(a) != len(b): return False
        for s, t in zip(a, b):
            if s.k != t.k or len(s.a) != len(t.a) or not all(node(x, y) for x, y in zip(s.a, t.a)): return False
            if lists(s):
                if len(lists(s)) != len(lists(t)) or not all(self.matching(x, y, pairs) for x, y in zip(lists(s), lists(t))): return False
            elif s.k in ('goto', 'label', 'fault') and s.v != t.v: return False
        return True

    def twin(self, a, b):
        """Can the statements b go, because a does the same?"""
        pairs = {}
        if not self.matching(a, b, pairs): return False
        inside = [{id(n) for s in everything(rows) for x in s.a for n in nodes(x)} for rows in (a, b)]
        for pair in pairs.items():
            for v, own in zip(pair, inside):
                if v.param or not any(s.k == 'set' and id(s.a[0]) in own for s in self.sets.get(v, ())): return False
            if any(id(n) not in inside[1] for n in self.uses.get(pair[1], ())): return False
        return True

    def finals(self, statements):
        """try { … } catch { X; throw; } X; is a finally block."""
        i = 0
        while i < len(statements):
            s = statements[i]
            i += 1
            if s.k != 'try' or s.c == 'finally' or not s.v[1] or s.v[1][-1].k != 'rethrow': continue
            last = s.v[1][:-1]
            if any(y.k in LEAVE + ('label',) or any(n.k == 'caught' for x in y.a for n in nodes(x)) for y in everything(last)): continue
            inside, moved = {y.v for y in everything(s.v[0]) if y.k == 'label'}, []

            def exits(body, loop):
                """The body without the copies of the finally block before its exits."""
                out = []
                for y in body:
                    if y.k == 'return' or y.k == 'goto' and y.v not in inside or y.k in ('break', 'continue') and not loop:
                        if last and self.twin(last, out[-len(last):]): del out[-len(last):]
                        elif last and y.k == 'goto':
                            j = next((j for j in range(i, len(statements)) if statements[j].k == 'label' and statements[j].v == y.v), None)
                            if j is None: return None
                            moved.append(j)
                        elif last: return None
                    if lists(y):
                        rows = [exits(x, loop and y.k != 'switch' or y.k in ('while', 'dowhile', 'for', 'foreach')) for x in lists(y)]
                        if any(r is None for r in rows): return None
                        was, y = y.was, N(y.k, y.a, tuple(rows) if isinstance(y.v, tuple) else rows[0], y.c)
                        y.was = was
                    out.append(y)
                return out
            body = exits(s.v[0], False)
            if body is None: continue
            if last and body and ends(body) and not ends(s.v[0]): continue
            jumps = [y for y in everything(self.l.body) if y.k == 'goto']
            own = {id(y) for y in everything(s.v[0])}
            if any(not ends(statements[:j]) or not self.twin(last, statements[j + 1:j + 1 + len(last)]) or any(y.v == statements[j].v and id(y) not in own for y in jumps) for j in set(moved)): continue
            falls = not ends(s.v[0])
            t = statements[i] if i < len(statements) else None
            if len(last) == 1 and last[0].k == 'if' and not last[0].v[1] and t and t.k == 'if' and not t.v[1] and len(t.v[0]) == 1 and t.v[0][0].k == 'return':  # if (!c) return; X; return;
                n = i + 1 + len(last[0].v[0])
                if n < len(statements) and statements[n].k == 'return' and self.matching(t.v[0], [statements[n]], {}): statements[i:n] = [N('if', [negate(self.l, t.a[0])], (statements[i + 1:n], []))]

            def endings(body):
                """The same for the paths that reach the end of the try block."""
                if ends(body): return body
                if self.twin(last, body[-len(last):]): return body[:-len(last)]
                if not body or body[-1].k != 'if': return None
                rows = [endings(x) for x in body[-1].v]
                return None if any(r is None for r in rows) else body[:-1] + [N('if', body[-1].a, tuple(rows))]
            within = endings(body) if last and falls else None
            if within is not None: body, falls = within, False
            if last and falls and not self.twin(last, statements[i:i + len(last)]):
                if not self.matching(last, statements[i:i + len(last)], {}) or not self.twin(statements[i:i + len(last)], last): continue
                last = statements[i:i + len(last)]  # what the finally block sets is used later
            for j in sorted(set(moved), reverse=True): del statements[j + 1:j + 1 + len(last)]
            if last and falls: del statements[i:i + len(last)]
            self.changed = True
            if last: statements[i - 1] = N('try', [], (body, last), 'finally')
            else: statements[i - 1:i] = body
            self.count()
        return statements

    def foreach(self, statements):
        for i, s in enumerate(statements):
            t = statements[i + 1] if i + 1 < len(statements) else None
            if t and t.k == 'try' and t.c == 'finally' and s.k == 'set' and s.a[0].k == 'cell' and self.calls(s.a[1], 'GetEnumerator') and s.a[0].v.var.type and self.disposal(t.v[1], 0, s.a[0].v.var, self.w.is_value(s.a[0].v.var.type)) == len(t.v[1]):
                loop = next((k for k, y in enumerate(t.v[0]) if y.k == 'while'), None)  # what follows the loop may run after the disposal
                if loop is not None and all(y.k in ('return', 'goto', 'break', 'continue') and not any(effects(x) for x in y.a) for y in t.v[0][loop + 1:]):
                    old = statements[i + 1:i + 2]
                    statements[i + 1:i + 2] = [*t.v[0][:loop + 1], *t.v[1], *t.v[0][loop + 1:]]
                    size = len(statements)
                    statements[i + 1 + loop].was = 'guarded'
                    self.foreach(statements)
                    if any(y is s for y in statements): statements[i + 1:i + 1 + len(t.v[0]) + len(t.v[1])] = old  # not a foreach after all
                    return statements
        for i, s in enumerate(statements):
            if s.k != 'set' or s.a[0].k != 'cell' or s.a[0].v.var.param or not self.calls(s.a[1], 'GetEnumerator'): continue
            v = s.a[0].v.var
            if not v.type or v.type[0] != 'def' or len(self.sets.get(v, ())) != 1: continue
            struct = self.w.is_value(v.type)
            def mentions(rows): return any(n.k == 'cell' and n.v.var is v for y in everything(rows) for x in y.a for n in nodes(x))
            j = next((j for j in range(i + 1, len(statements)) if mentions([statements[j]])), None)
            if j is None or statements[j].k != 'while' or not self.calls(statements[j].a[0], 'MoveNext', v): continue
            loop, source = statements[j], self.l.target(bare(s.a[1]))[1][0]
            source = bare(source).a[0] if bare(source).k in ('ref', 'addr') else source
            between = statements[i + 1:j]
            changed = {y.a[0].v.var for y in between if y.k == 'set' and y.a[0].k == 'cell'}
            if any(y.k != 'set' or y.a[0].k != 'cell' or effects(y.a[1]) for y in between) or changed & {n.v.var for n in nodes(source) if n.k == 'cell'}: continue
            after = self.disposal(statements, j + 1, v, struct)
            if not after and not struct or mentions(statements[j + 1 + after:]): continue
            body = loop.v if loop.was == 'guarded' else self.leaving(loop.v, v, struct, bool(after))
            if body is None: continue
            made = self.item(body, v, struct)
            if made is None: continue
            body, item = made
            new = N('foreach', [source], body)
            new.c = item
            new.was = (s, loop.a[0], self.current, statements[j + 1:j + 1 + after])
            statements[i:j + 1 + after] = [*between, new]
            self.changed = True
            return self.foreach(statements)
        return statements

    def leaving(self, body, v, struct, strict, depth=0):
        """The body without the disposals before its exits; None when an exit forgets it."""
        out, gone = [], 0  # gone: this far the statements belong to the disposal
        for i, s in enumerate(body):
            if i < gone: continue
            n = self.disposal(body, i, v, struct)
            if n and i + n < len(body) and body[i + n].k in ('return', 'goto', 'break'): gone = i + n; continue
            if s.k in ('return', 'goto') and strict and not (i and gone == i): return None
            if lists(s):
                rows = [self.leaving(x, v, struct, strict, depth + 1) for x in lists(s)]
                if any(r is None for r in rows): return None
                was, s = s.was, N(s.k, s.a, tuple(rows) if isinstance(s.v, tuple) else rows[0], s.c)
                s.was = was
            out.append(s)
        return out

    def item(self, body, v, struct):
        """(body, loop variable) with every use of the current element turned into the loop variable"""
        spots = []
        def current(n):
            if struct and n.k == 'cell' and n.v.var is v:
                hit = next((r for r in self.w.layout(v.type) if CURRENT(r[1])), None)
                return hit if hit and hit[0] <= n.v.lo - v.lo and n.v.lo - v.lo + n.v.size <= hit[0] + self.w.size(hit[2]) else None
            if self.calls(n, 'get_Current', v): return (0, '', self.l.target(bare(n))[0].returns)
            return None
        bad = False
        def visit(n, top):
            nonlocal bad
            hit = current(n)
            if hit: spots.append((n, hit)); return
            if n.k == 'cell' and n.v.var is v: bad = True
            for x in n.a: visit(x, False)
        for s in everything(body):
            for k, x in enumerate(s.a):
                if s.k == 'set' and not k and x.k == 'cell' and x.v.var is v: return None
                visit(x, True)
        if bad: return None
        kinds = {hit[2] for _, hit in spots}
        if len(kinds) > 1: return None
        t = next(iter(kinds), None)
        first = body[0] if body else None
        w, self.current = None, None
        if spots:
            n, hit = spots[0]
            self.current = clone(n)
            if n.k == 'cell':
                c = self.w.native.ctype(hit[2]).lstrip('=')
                self.current = N('cell', [], Access(v.store, v.lo + hit[0], self.w.size(hit[2]), None, True, False, c), c)
                self.current.v.var = v
        if t is not None and first is not None and first.k == 'set' and first.a[0].k == 'cell' and not first.a[0].v.var.param and first.a[0].v.size == first.a[0].v.var.size:
            x = bare(first.a[1])
            y = bare(x.a[0]) if x.k in ('castclass', 'unboxed') else x
            if any(y is n for n, _ in spots) and (y.k != 'cell' or y.v.size == self.w.size(t)) and (x is y or t == ('prim', 28)):
                w, kind = first.a[0].v.var, (x.v if x is not y else t)
                inside = {id(n) for s in everything(body) for z in s.a for n in nodes(z)}
                if len(self.sets.get(w, ())) != 1 or any(id(n) not in inside for n in self.uses.get(w, ())) or w.type != kind: w = None
                else: self.current, body, spots = clone(first.a[1]), body[1:], [q for q in spots if q[0] is not y]
        if w is None:
            kind = t or self.w.plain(next((r[2] for r in self.w.layout(v.type) if CURRENT(r[1])), None) if struct else None) or ('prim', 28)
            w = Var('%%each%d' % len(self.l.flow.vars), 0, self.w.size(kind) if self.w.is_value(kind) else 8)
            w.type, w.made = kind, True
            self.l.flow.vars.append(w)
        def whole(): 
            a = Access(w.store, w.lo, w.size, None, True, False, 'undefined')
            a.var = w
            return N('cell', [], a, self.w.native.ctype(w.type).lstrip('='))
        if spots and w.type != t: return None
        for n, hit in spots:
            if n.k == 'cell': n.v.store, n.v.lo, n.v.var = w.store, w.lo + n.v.lo - v.lo - hit[0], w
            else:
                n = bare(n)
                x = whole()
                n.k, n.a, n.v, n.c = x.k, x.a, x.v, x.c
        for m in (self.l.memo, self.l.places, self.l.chosen): m.clear()
        w.accesses.append(whole().v)
        # C# does not let anybody change the loop variable
        fixed = True
        for s in everything(body):
            for k, x in enumerate(s.a):
                for n in nodes(x):
                    if s.k == 'set' and n is s.a[0] and n.k == 'cell' and n.v.var is w: fixed = False
                    if n.k in ('ref', 'addr') and n.a[0].k == 'cell' and n.a[0].v.var is w and not any(self.calls(y, z) for y in nodes(x) if y.k == 'call' and any(bare(q) is n for q in y.a[:1]) for z in [self.l.target(y)[0].name.rsplit('.', 1)[-1]] if z.startswith(('get_', 'ToString', 'Equals', 'GetHashCode'))): fixed = False
        if not fixed:
            u = Var('%%each%d' % len(self.l.flow.vars), 0, w.size)
            u.type, u.made = w.type, True
            self.l.flow.vars.append(u)
            a, b = whole(), whole()
            a.v.use, a.v.define = False, True
            b.v.var, b.v.store = u, u.store
            u.accesses.append(b.v)
            body = [N('set', [a, b], None, a.c), *body]
            w = u
        x = whole() if fixed else b
        return body, N('cell', [], x.v, x.c)

    # ---- loops ----------------------------------------------------------------------------------
    def loops(self, statements):
        out = []
        for s in statements:
            after = []
            if s.k == 'dowhile' and TRUE(s.a[0]): s = N('while', s.a, s.v, s.c)
            if s.k == 'while' and TRUE(s.a[0]) and s.v and s.v[0].k == 'if' and not s.v[0].v[1] and ends(s.v[0].v[0]):
                leave, rest = s.v[0].v[0], s.v[1:]
                if leave[-1].k == 'break' and not breaks(leave[:-1]) and (len(leave) == 1 or not breaks(rest)) or leave[-1].k in ('return', 'throw', 'fault', 'goto') and not breaks(rest) and not breaks(leave) and not breaks(leave, 'continue'):
                    s = N('while', [negate(self.l, s.v[0].a[0])], rest)
                    after = leave[:-1] if leave[-1].k == 'break' else leave
            if s.k == 'while' and s.v and s.v[-1].k == 'continue': s.v = s.v[:-1]
            if s.k == 'for' and not hasattr(s.c, 'k') and out and out[-1].k == 'set' and out[-1].a[0].k == 'cell' and not out[-1].a[0].v.var.param and out[-1].a[0].v.size == out[-1].a[0].v.var.size and any(y.k == 'set' and y.a[0].k == 'cell' and y.a[0].v.var is out[-1].a[0].v.var for y in s.v[0]): s.c = out.pop()
            if s.k == 'while' and out and s.v and not breaks(s.v, 'continue'):
                p, last = out[-1], s.v[-1]
                if p.k == last.k == 'set' and p.a[0].k == last.a[0].k == 'cell' and p.a[0].v.var is last.a[0].v.var and not p.a[0].v.var.param and any(n.k == 'cell' and n.v.var is p.a[0].v.var for n in nodes(s.a[0])) \
                        and last.a[1].k == 'bin' and bare(last.a[1].a[0]).k == 'cell' and bare(last.a[1].a[0]).v.var is p.a[0].v.var and last.a[1].a[1].k == 'num':
                    s = N('for', s.a, ([last], s.v[:-1]))
                    s.c = p
                    out.pop()
            out.append(s)
            out += after
            if after and ends(after): break_at = len(out)
        return out
