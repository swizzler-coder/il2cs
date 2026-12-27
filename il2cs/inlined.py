"""Finds constructors that the compiler copied into their callers, and into the constructors of derived classes."""
from .flow import clone, effects, everything, lists, nodes
from .lift import Failure, bare, same
from .lower import Access, N

VOID = ('prim', 28)


def plain(n):
    while n.k in ('cast', 'typed'): n = n.a[0]
    return n


def heap(n): return any(x.k in ('load', 'statics') for x in nodes(n))


def touches(s, this): return any(this(n) for y in everything([s]) for x in y.a for n in nodes(x))


class Constructor:
    """The statements of one constructor. The call of another constructor is a statement of kind 'chain'."""
    def __init__(self, lift):
        self.lift, self.body = lift, lift.body
        names = list(lift.param)
        self.this, self.params, self.sig = names[0], names[1:], lift.sig

    def statements(self, args=None, this=None):
        """A copy with other expressions in place of the parameters."""
        given = dict(zip(self.params, args or ()))

        def change(n):
            if n.k == 'cell' and n.v.var.param == self.this and this is not None: return clone(this)
            if n.k == 'cell' and n.v.var.param in given:
                if n.v.size != n.v.var.size: raise Failure('part of a constructor argument')
                return clone(given[n.v.var.param])
            n.a = [change(x) for x in n.a]
            return n

        def copy(s):
            r = N(s.k, [change(clone(x)) for x in s.a], s.v, s.c)
            if lists(s): r.v = tuple([copy(x) for x in b] for b in s.v) if isinstance(s.v, tuple) else [copy(x) for x in s.v]
            return r
        return [copy(s) for s in self.body]


class Constructors:
    """Constructors by method, made when somebody asks for them."""
    def __init__(self, world, names, make):
        self.w, self.names, self.make = world, names, make
        self.known, self.busy, self.met = {}, set(), False

    def of(self, owner):
        """Methods that construct this class, or None for a class whose code is unknown."""
        if owner[0] != 'def': return None
        m = self.w.m
        t = m.types[owner[1]]
        return [i for i in range(t.methodStart, t.methodStart + t.methodCount) if m.string(m.methods[i].name) == '.ctor'] if t.methodCount else []

    def get(self, index):
        if index in self.busy:
            self.met = True
            return None
        if index not in self.known:
            self.busy.add(index)
            met, self.met = self.met, False
            kept = self.names.alias, self.names._text
            try: self.known[index] = self.make(index)
            except Exception: self.known[index] = None  # what cannot be read cannot be recognised either
            finally:
                self.busy.discard(index)
                self.names.alias, self.names._text = kept
            half = self.met and self.busy  # made while one it needs was not ready: good for now, not for later
            self.met = met or bool(half)
            if half: return self.known.pop(index)
        return self.known[index]

    def idle(self, index):
        """Does this constructor do nothing at all?"""
        c = self.get(index)
        if c is None: return False
        return all(s.k == 'chain' and (s.v.owner == VOID or self.idle(s.v.index)) for s in c.body)


class Match:
    """One attempt to find a constructor in the statements after an allocation."""
    def __init__(self, constructors, lift, this):
        self.all, self.l, self.this = constructors, lift, this
        self.bound, self.vars = {}, {}

    def run(self, ctor, code, start, near=False):
        """(positions of its statements, arguments) or None"""
        self.code, self.start, self.used, self.near = code, start, [], near
        self.other = ctor.lift
        try:
            if not self.sequence(ctor.body, ctor): return None
        except Failure: return None
        args = [self.bound.get((id(ctor), p)) for p in ctor.params]
        if not self.used and any(a is None for a in args): return None
        return self.used, [N('num', [], 0) if a is None else a for a in args]

    def sequence(self, body, ctor):
        for s in body:
            if s.k == 'chain':
                if s.v.owner == VOID: continue
                at = self.find(s, ctor)
                if at is not None: self.used.append(at); continue
                base = self.all.get(s.v.index)
                if base is None: return self.all.of(s.v.owner) is None
                if not self.sequence(base.statements(s.a[1:], s.a[0]), ctor): return False
                continue
            at = self.find(s, ctor)
            if at is None: return False
            self.used.append(at)
        return True

    def find(self, s, ctor):
        for k in range(self.start, len(self.code)):
            if k in self.used: continue
            kept = dict(self.bound), dict(self.vars)
            if self.statement(s, self.code[k], ctor): return k
            self.bound, self.vars = kept
            if not self.passes(self.code[k], bool(self.used)): return None
        return None

    def passes(self, k, begun):
        """May this statement stay between those of the constructor?"""
        if k.k != 'set': return not begun and not self.near and k.k in ('do', 'chain') and not touches(k, self.this)
        if not touches(k, self.this): return not effects(k.a[1]) or all(not heap(self.code[u].a[-1]) for u in self.used if self.code[u].k == 'set')
        t = k.a[0]
        return t.k == 'load' and self.this(bare(t.a[0])) and not any(self.this(n) for x in [k.a[1], *t.a[1:]] for n in nodes(x)) and not effects(k.a[1])

    def statement(self, a, b, ctor):
        if a.k == 'chain':
            if b.k == 'chain': return a.v.index == b.v.index and self.every(a.a, b.a, ctor)
            if b.k != 'do' or b.a[0].k != 'call': return False
            sig, args = self.l.target(b.a[0])
            return sig.index == a.v.index and self.every(a.a, args, ctor)
        if a.k != b.k or len(a.a) != len(b.a) or len(lists(a)) != len(lists(b)): return False
        if not self.every(a.a, b.a, ctor): return False
        if not lists(a): return a.v == b.v or a.k in ('set', 'do')
        return all(len(x) == len(y) and all(self.statement(p, q, ctor) for p, q in zip(x, y)) for x, y in zip(lists(a), lists(b)))

    def every(self, a, b, ctor): return len(a) == len(b) and all(self.same(x, y, ctor) for x, y in zip(a, b))

    def same(self, a, b, ctor):
        whole = b
        a, b = plain(a), plain(b)
        if a.k == 'cell' and a.v.var.param:
            p = a.v.var.param
            if p == ctor.this: return self.this(b)
            if a.v.size != a.v.var.size: return False
            key = id(ctor), p
            if key in self.bound: return same(plain(self.bound[key]), b)
            if any(self.this(n) for n in nodes(b)): return False
            self.bound[key] = whole
            return True
        if a.k != b.k or len(a.a) != len(b.a):
            return a.k in ('num', 'null', 'zero') and b.k in ('num', 'null', 'zero') and not a.v and not b.v
        if a.k == 'cell':
            x, y = a.v, b.v
            if y.var.param or (x.lo - x.var.lo, x.size) != (y.lo - y.var.lo, y.size): return False
            return self.vars.setdefault(id(x.var), y.var) is y.var
        if a.k == 'call':
            p, q = self.other.target(a), self.l.target(b)
            return p[0].index == q[0].index and self.every(p[1], q[1], ctor)
        if a.k == 'new':
            if a.v[0][:2] != b.v[0][:2] or (a.v[1] and a.v[1].index) != (b.v[1] and b.v[1].index): return False
        elif not self.alike(a.v, b.v): return False
        return self.every(a.a, b.a, ctor)

    def alike(self, a, b):
        """The same, apart from what stands for type parameters."""
        if isinstance(a, tuple) and isinstance(b, tuple):
            if a[:1] == ('var',): return True
            if len(a) == len(b): return all(self.alike(x, y) for x, y in zip(a, b))
        return a == b or hasattr(a, 'index') and hasattr(b, 'index') and a.index == b.index


def whole(all_, ctor, args, this):
    """The statements of a constructor and of all it calls for its base classes."""
    out = []
    for s in ctor.statements(args, this):
        if s.k != 'chain': out.append(s); continue
        if s.v.owner == VOID: continue
        c = all_.get(s.v.index)
        if c is None: raise Failure('constructor of a base class is not known')
        out += whole(all_, c, s.a[1:], s.a[0])
    return out


def objects(tidy, statements):
    """Puts 'new T(…)' where an allocation is followed by the statements of a constructor of T. An object made inside
    another constructor has to be recognised first, so this starts at the end; the outer one gets its turn in the next pass."""
    all_, l = tidy.w.constructors, tidy.l
    for s in reversed(statements):
        if lists(s): s.v = tuple(objects(tidy, x) for x in s.v) if isinstance(s.v, tuple) else objects(tidy, s.v)
    done = set()  # locals that hold an object recognised in this pass
    i = len(statements)
    while i:
        s = statements[i - 1]
        at_, i = i, i - 1
        n = bare(s.a[1]) if s.k == 'set' else None
        if n is None or n.k != 'new0' or n.v[0] != 'def' or all_ is None: continue
        t, place = n.v, s.a[0]
        rows = all_.of(t)
        if not rows: continue
        known = [k for k in rows if all_.get(k) is not None]
        if place.k == 'cell':
            v = place.v.var
            this = lambda x: x.k == 'cell' and x.v.var is v and x.v.size == v.size
        else: this = lambda x: x.k == place.k and same(x, place)
        i = at_
        if any(touches(y, this) and any(x.k == 'cell' and x.v.var in done for z in y.a for x in nodes(z)) for y in statements[i:]):
            tidy.changed = True
            i -= 1
            continue
        best = None
        for k in known:
            c = all_.get(k)
            found = Match(all_, l, this).run(c, statements, i, True)
            if found and (best is None or len(found[0]) > len(best[1])): best = (k, *found)
        calls = [y for y in statements[i:] if y.k == 'do' and y.a[0].k == 'call' and y.a[0].a and this(bare(y.a[0].a[0])) and l.target(y.a[0])[0].name == '.ctor']
        if best and (best[1] or not calls):
            k, used, args = best
            sig = l.names.signature(k, t[2])
            value = N('new', args, (t, sig), n.c)
            last = max(used, default=i - 1)
            moved = [statements[j] for j in range(i, last + 1) if j not in used and touches(statements[j], this)]
            stay = [statements[j] for j in range(i, last + 1) if j not in used and not touches(statements[j], this)]
            written = {y.a[0].v.var for y in stay if y.k == 'set' and y.a[0].k == 'cell'}
            if not any(x.k == 'cell' and x.v.var in written for y in moved for z in y.a for x in nodes(z)):
                statements[i - 1:last + 1] = [*stay, N('set', [place, value], s.v, s.c), *moved]
                tidy.changed = True
                if place.k == 'cell': done.add(place.v.var)
                i -= 1
                continue
        empty = [k for k in rows if not tidy.w.m.methods[k].paramCount]
        if empty and not calls and (all_.get(empty[0]) is None and len(known) < len(rows) or all_.idle(empty[0])): i -= 1; continue  # 'new T()' does the same
        if not known and empty and not calls: i -= 1; continue
        for y in calls:
            sig, args = l.target(y.a[0])
            c = all_.get(sig.index) if sig.owner != VOID else None
            if sig.owner != VOID and c is None: raise Failure('object used before its constructor')
            at = next(j for j, z in enumerate(statements) if z is y)
            statements[at:at + 1] = whole(all_, c, args[1:], args[0]) if c else []
        n.k = 'bare'  # nothing but the allocation
        i -= 1
    return statements


def base(tidy, statements):
    """The constructor of the base class, when its statements were copied into this one."""
    l, w = tidy.l, tidy.w
    all_, t = w.constructors, l.sig.owner
    if all_ is None or l.sig.name != '.ctor' or w.is_value(t) or t[0] != 'def': return statements
    parent, calls = w.parent(t), [s for s in statements if s.k == 'chain']
    if not parent or parent == VOID or parent[0] != 'def': return statements
    if any(s.v.owner[:2] in (t[:2], parent[:2]) for s in calls): return statements
    rows = [k for k in all_.of(parent) or () if all_.get(k) is not None]
    if not rows:
        if calls: raise Failure('constructor of the base class was not recognised')
        return statements
    me = next(iter(l.param))
    this, best = lambda x: x.k == 'cell' and x.v.var.param == me, None
    for k in rows:
        for start in range(len(statements) + 1):
            found = Match(all_, l, this).run(all_.get(k), statements, start)
            if found and (best is None or len(found[0]) > len(best[1])): best = (k, *found)
            if found: break
    if best is None: raise Failure('constructor of the base class was not recognised')
    k, used, args = best
    sig = l.names.signature(k, parent[2])
    at = min(used, default=0)
    if not used and not sig.params: return statements
    v = next((v for v in l.flow.vars if v.param == me), None)
    if v is None: raise Failure('constructor of the base class was not recognised')
    here = Access(v.store, v.lo, v.size, None, True, False, 'Object*')
    here.var = v
    out = [s for j, s in enumerate(statements) if j not in used]
    out.insert(sum(j not in used for j in range(at)), N('chain', [N('cell', [], here, 'Object*'), *args], sig))
    return out
