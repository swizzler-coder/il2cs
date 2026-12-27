"""Recovers types, finds out exactly which methods are called and simplifies the result. One Lift per function."""
import struct
from collections import Counter
from .flow import Flow, Normal, clone, effects, everything, lists, nodes, reads, snapshot
from .lower import Access, Lower, N, Unsupported
from .world import RAW, Function

LEAVE = ('return', 'goto', 'break', 'continue', 'throw', 'rethrow', 'fault', 'badcast')

OBJECT, STRING, BOOL, INT, UINT, LONG, FLOAT, DOUBLE = [('prim', k) for k in (28, 14, 2, 8, 9, 10, 12, 13)]
RAWC = {1: 'undefined1', 2: 'undefined2', 4: 'undefined4', 8: 'undefined8'}
WHOLE = {1: ('prim', 5), 2: ('prim', 7), 4: INT, 8: LONG}
INTEGERS = {3, 4, 5, 6, 7, 8, 9, 10, 11, 24, 25}


class Failure(Unsupported):
    def __init__(self, text, detail=''):
        super().__init__(text)
        self.detail = detail


def same(a, b):
    """Do two expressions read the same thing?"""
    if a.k == 'cast' and b.k != 'cast': return same(a.a[0], b)
    if b.k == 'cast' and a.k != 'cast': return same(a, b.a[0])
    if a.k != b.k or len(a.a) != len(b.a): return False
    if a.k == 'cell':
        if a.v.var is not b.v.var or a.v.var is None and a.v.store != b.v.store or (a.v.lo, a.v.size) != (b.v.lo, b.v.size): return False
    elif a.v != b.v or a.k in ('cast', 'conv') and a.c != b.c: return False
    return all(same(x, y) for x, y in zip(a.a, b.a))


def calls_in(statements):
    return Counter((n.k, n.v.name if n.k == 'call' else str(n.v)) for s in everything(statements) for x in s.a for n in nodes(x) if n.k in ('call', 'icall', 'pcall', 'vcall', 'new', 'exchange'))


def clone_set(s): return N('set', [clone(x) for x in s.a], s.v, s.c)


def bare(n):
    """Without the pointer casts, which only served C."""
    while n.k == 'cast' and (n.c.endswith('*') or n.c in ('longlong', 'ulonglong', 'undefined8')): n = n.a[0]
    return n


def strip_numbers(n):
    while n.k == 'cast': n = n.a[0]
    return n


class Lift:
    def __init__(self, world, names, item, parsed):
        self.w, self.names = world, names
        self.sig = names.signature(*item)
        low = Lower(world, parsed, names)
        normal = Normal()
        self.normal = normal
        lowered = low.statements(low.body)
        made = calls_in(lowered) if world.checking else None
        self.body = normal.body(lowered)
        self.lost = made - calls_in(self.body) if world.checking else None  # calls that went missing before the comparison starts
        if low.open: self.sized(low.open)
        self.low, self.start = low, snapshot(self.body) if world.checking else None
        self.marked = False  # lifted from the text that shows the finally blocks
        self.body = self.zeros(self.boxes(self.unrolled(self.choices(self.events(self.arrays(self.body))))))
        self.parameters(low)
        self.spared()
        self.halves_made = 0
        self.memo, self.chosen, self.places, self.alone, self.goal, self.flows, self.fresh = {}, {}, {}, set(), {}, {}, {}
        self.nodes = []  # everything the tables above know by its address stays alive, so that nothing else gets that address
        self.solve()

    def arrays(self, statements):
        """An array that is filled from a constant in the program gets its elements where it is made."""
        gone = set()
        for i, s in enumerate(statements):
            for x in lists(s): self.arrays(x)
            if s.k != 'do' or s.a[0].k != 'call' or not s.a[0].v.name.endswith('InitializeArray') or len(s.a[0].a) < 2: continue
            to, data = strip_numbers(s.a[0].a[0]), strip_numbers(s.a[0].a[1])
            made = next((p for p in reversed(statements[:i]) if p.k == 'set' and same(p.a[0], to)), None) if to.k == 'cell' and data.k == 'fieldref' else None
            if made is None or strip_numbers(made.a[1]).k != 'newarr' or strip_numbers(strip_numbers(made.a[1]).a[0]).k != 'num': continue
            new = strip_numbers(made.a[1])
            count, blob = int(strip_numbers(new.a[0]).v), self.w.p.initial(int(data.v))
            kind = self.w.primitive(new.v[1])
            size = self.w.size(new.v[1]) if self.w.is_value(new.v[1]) else 0
            code = {2: 'B', 3: 'H', 4: 'b', 5: 'B', 6: 'h', 7: 'H', 8: 'i', 9: 'I', 10: 'q', 11: 'Q', 12: 'f', 13: 'd'}.get(kind)
            if blob is None or not code or len(blob) < size * count: continue
            values = struct.unpack('<%d%s' % (count, code), blob[:size * count])
            new.a += [N('typed', [N('num', [], v, 'real' if code in 'fd' else 'bool' if kind == 2 else 'int')], new.v[1], RAWC.get(size, '')) for v in values]
            gone.add(id(s))
        statements[:] = [s for s in statements if id(s) not in gone]
        return statements

    def events(self, statements):
        """What 'event += handler' becomes: a loop that tries until nobody else changed the event meanwhile."""
        i = 0
        while i < len(statements):
            s = statements[i]
            for x in lists(s): self.events(x)
            i += 1
            if s.k != 'dowhile': continue
            inside = list(everything(s.v))
            swaps = [n for y in inside for x in y.a for n in nodes(x) if n.k == 'exchange']
            calls = [n for y in inside for x in y.a for n in nodes(x) if n.k in ('call', 'icall', 'pcall', 'vcall')]
            if len(swaps) != 1 or len(calls) != 1 or calls[0].v.name not in ('Delegate__Combine', 'Delegate__Remove', 'Delegate$$Combine', 'Delegate$$Remove'): continue
            place, old, handler = swaps[0].a[0], bare(swaps[0].a[2]), calls[0].a[1]
            if old.k != 'cell' or not same(bare(calls[0].a[0]), old): continue
            mine = {y.a[0].v.store for y in inside if y.k == 'set' and y.a[0].k == 'cell'}
            if any(y.k == 'set' and y.a[0].k != 'cell' or y.k not in ('set', 'if', 'badcast', 'do') for y in inside) or any(n.k == 'cell' and n.v.store in mine for x in (handler, place) for n in nodes(x)): continue
            first = next((j for j in range(i - 2, -1, -1) if statements[j].k == 'set' and same(statements[j].a[0], old)), None)
            if first is None or not same(bare(statements[first].a[1]), bare(place)) or any(effects(x) for y in statements[first + 1:i - 1] for x in y.a): continue
            t = next((n.v for y in inside for x in y.a for n in nodes(x) if n.k in ('as', 'castclass')), None)
            statements[i - 1] = N('do', [N('event', [place, handler], ('+' if 'Combine' in calls[0].v.name else '-', calls[0].v, t), 'void')])
            del statements[first]
            i -= 1
        return statements

    def sized(self, open_):
        """Identical functions of several structs share one address. What else happens to the struct tells which it is, and how big."""
        w, places = self.w, {}
        for n in [n for s in everything(self.body) for x in s.a for n in nodes(x) if n.k == 'cell' and n.v.options]: places.setdefault((n.v.store, n.v.lo), []).append(n)
        if not places: return
        votes = {k: {} for k in places}
        generic = lambda t: (t[0], t[1]) if t[0] == 'def' else t
        def vote(k, t, weight):
            if t and t[0] == 'def': votes[k][generic(t)] = votes[k].get(generic(t), 0) + weight; full.setdefault((k, generic(t)), t)
        full = {}
        for k, rows in places.items():
            for n in rows:
                for t in {generic(t): t for t in n.v.options}.values(): vote(k, t, 1)
        starts, touched = {}, {}  # where things begin that somebody has the address of; the bytes that are used on their own
        for s in everything(self.body):
            for x in s.a:
                for n in nodes(x):
                    if n.k in ('ref', 'addr') and n.a[0].k == 'cell': starts.setdefault(n.a[0].v.store, set()).add(n.a[0].v.lo)
                    if n.k == 'cell' and not n.v.agg and not n.v.options and n.v.size <= 8 and not (s.k == 'set' and n is s.a[0] and s.a[1].k in ('null', 'num')): touched.setdefault(n.v.store, set()).update(range(n.v.lo, n.v.lo + n.v.size))
        for k in places:
            inside = [at - k[1] for at in starts.get(k[0], ()) if at > k[1]]
            for t, full_ in [(t, full[k, t]) for t in votes[k]]:
                size, fields = w.size(full_), {o for o, *_ in w.leaves(full_)}
                seen = touched.get(k[0], ())
                if any(0 < sum(k[1] + o + i in seen for i in range(n)) < n for o, n, *_ in w.leaves(full_)): votes[k][t] -= 2  # half of a field
                if any(at < size and at not in fields for at in inside) or any(at < size and at % 8 == 0 and at > 8 for at in inside): votes[k][t] -= 3
        whole = {}
        for s in everything(self.body):
            for x in s.a:
                for n in nodes(x):
                    if n.k == 'cell' and n.v.agg and not n.v.options and w.is_value(n.v.agg): whole.setdefault(n.v.store, {})[n.v.lo] = n.v.agg
        for s in everything(self.body):
            x = bare(s.a[1]) if s.k == 'set' and s.a[0].k == 'cell' else None
            if not x or x.k != 'cell' or x.v.size > 16 or (s.a[0].v.store, s.a[0].v.lo) not in places: continue
            for lo, t in whole.get(x.v.store, {}).items():  # a copy of a field of another struct
                field = next((ft for o, n, ft, _ in w.layout(t) if o == x.v.lo - lo and w.is_value(ft) and w.layout(ft)), None)
                if field: vote((s.a[0].v.store, s.a[0].v.lo), field, 6)
        for s in everything(self.body):
            for x in s.a:
                for n in nodes(x):
                    if n.k == 'cell' and n.v.agg and (n.v.store, n.v.lo) in places: vote((n.v.store, n.v.lo), n.v.agg, 4)
            if s.k != 'set' or s.a[0].k != 'cell': continue
            x, to = bare(s.a[1]), s.a[0].v
            if x.k == 'cell' and x.v.size <= 16:  # a piece of another struct at the same offset
                for lo, t in whole.get(x.v.store, {}).items():
                    if lo <= x.v.lo < lo + w.size(t) and (to.store, to.lo - x.v.lo + lo) in places: vote((to.store, to.lo - x.v.lo + lo), t, 4)
            if x.k != 'load' or x.v[2] > 16: continue
            base = x.a[0]
            t = w.tree(base.c[:-1]) if base.c and base.c.endswith('*') else None
            if t and t[0] == 'array' and w.is_value(t[1]) and w.layout(t[1]) and x.v[0] >= 0x20 and (len(x.a) == 1 or x.v[1] == (w.size(t[1]),)):  # a piece of an element
                at = to.lo - (x.v[0] - 0x20) % w.size(t[1])
                if (to.store, at) in places: vote((to.store, at), t[1], 4)
            if len(x.a) > 1: continue
            if t and w.is_value(t) and w.layout(t) and (to.store, to.lo - x.v[0]) in places: vote((to.store, to.lo - x.v[0]), t, 4)
        sure = {k: full[k, t] for k in places for t, x in votes[k].items() if x >= 4 and x == max(votes[k].values()) and (k, t) in full}
        for s in everything(self.body):  # and a copy of a struct that is known by now
            x = bare(s.a[1]) if s.k == 'set' and s.a[0].k == 'cell' else None
            if not x or x.k != 'cell' or x.v.size > 16: continue
            for (store, lo), t in sure.items():
                at = s.a[0].v.store, s.a[0].v.lo - x.v.lo + lo
                if store == x.v.store and lo <= x.v.lo < lo + w.size(t) and at in places and at not in sure: vote(at, t, 4)
        for k, rows in places.items():
            best = max(votes[k].values())
            for n in rows:
                here = {generic(t): t for t in n.v.options}
                top = [t for t in here if votes[k].get(t, 0) == best]
                if not top or n.v.guess and generic(n.v.guess) in top: continue
                sizes = {w.size(here[t]) for t in top}
                if not n.v.guess and best < 4 and len(sizes) > 1: continue
                t = here[max(top, key=lambda t: len(w.layout(here[t])))] if (k, top[0]) not in full else full[k, top[0]]
                n.v.guess, n.v.size, n.c = t, w.size(t), w.native.ctype(t).lstrip('=')
                n.v.c = n.c
        for s in everything(self.body):
            for x in s.a:
                for n in nodes(x):
                    if n.k == 'addr' and n.a[0].k == 'cell' and n.a[0].v.options and n.a[0].v.guess: n.k, n.c = 'ref', n.a[0].c + '*'

    def parameters(self, low):
        """Which C parameter stands for which C# one."""
        names = [n for n in low.params if n != '__return_storage_ptr__']
        self.param, self.size = {}, {}
        if not self.sig.static and names:
            t = self.sig.owner
            self.param[names.pop(0)] = (('ptr', t) if self.w.is_value(t) else t, 'this', 'this')
        for name, (t, mode, own) in zip(names, self.sig.params): self.param[name] = (t, own, mode)
        for n in low.params:
            c = low.local[n]
            self.size[n] = 8 if c.endswith('*') else self.w.csize(c)

    # ---- structs copied by a counted loop -------------------------------------------------------
    def moved(self, loop, count, after, before=()):
        """A loop that copies a struct block by block, with the rest copied behind it: (statements instead of it, number of statements behind it that belong to it)."""
        env, wrote, names = {}, {}, []
        size = self.w.csize

        def place(n):
            x = strip_numbers(n) if n.k != 'cell' else n
            while x.k == 'cast': x = x.a[0]
            if x.k == 'cell' and x.v.size == 8:
                k = x.v.store, x.v.lo
                if k not in env and (x.c or '').endswith('*') and len(names) < 2: names.append(k); env[k] = k, 0
                p = env.get(k)
                return p if isinstance(p, tuple) else None
            if x.k == 'bin' and x.v == '+' and x.a[1].k == 'num':
                p = place(x.a[0])
                return p and (p[0], p[1] + x.a[1].v)
            if x.k == 'addr' and x.a[0].k == 'load' and len(x.a[0].a) == 1:
                p = place(x.a[0].a[0])
                return p and (p[0], p[1] + x.a[0].v[0])
            return None

        def bytes_(n):
            if n.k == 'load' and len(n.a) == 1:
                p = place(n.a[0])
                return p and [(p[0], p[1] + n.v[0] + i) for i in range(n.v[2])]
            if n.k == 'cell':
                k = n.v.store
                rows = [env.get((k, 'byte', i)) for i in range(n.v.lo, n.v.lo + n.v.size)]
                return rows if any(rows) else None
            if n.k == 'cast':
                r = bytes_(n.a[0])
                return r and (r + [None] * 8)[:size(n.c) if n.c else len(r)]
            if n.k == 'sub':
                r = bytes_(n.a[0])
                return r and r[n.v[0]:n.v[0] + n.v[1]]
            if n.k == 'make':
                rows = self.w.layout(n.v)
                if not rows or len(rows) != len(n.a): return None
                r = [None] * self.w.size(n.v)
                for row, x in zip(rows, n.a):
                    b = bytes_(x)
                    if b is None: return None
                    for i, y in enumerate(b[:self.w.size(row[2])]): r[row[0] + i] = y
                return r
            if n.k == 'bin' and n.v == '>>' and n.a[1].k == 'num' and not n.a[1].v % 8:
                r = bytes_(n.a[0])
                return r and r[n.a[1].v // 8:] + [None] * (n.a[1].v // 8)
            return None

        def run(s):
            if s.k != 'set' or effects(s.a[1]): return False
            to, x = s.a
            if to.k == 'cell':
                p, r = place(x), None
                if p is None:
                    r = bytes_(x)
                    if r is None: return False
                    for i, b in enumerate((r + [None] * 16)[:to.v.size]): env[to.v.store, 'byte', to.v.lo + i] = b
                env[to.v.store, to.v.lo] = p
                return True
            if to.k == 'load' and len(to.a) == 1:
                p, r = place(to.a[0]), bytes_(x)
                if p is None or r is None or len(r) < to.v[2]: return False
                for i in range(to.v[2]):
                    b = p[1] + to.v[0] + i
                    if wrote.get(b, (p[0], r[i])) != (p[0], r[i]): return False
                    wrote[b] = p[0], r[i]
                return True
            return False
        def foreign(s):
            """A local that gets the value of another one, which has nothing to do with the copy, in every round."""
            if s.k != 'set' or s.a[0].k != 'cell' or strip_numbers(s.a[1]).k != 'cell': return False
            to, x = s.a[0].v, strip_numbers(s.a[1]).v
            if to.store.startswith('<') or (to.store, to.lo) in names or (x.store, x.lo) in names or any(y is not s and y.a[0].k == 'cell' and y.a[0].v.store == x.store and y.a[0].v.lo < x.lo + x.size and x.lo < y.a[0].v.lo + y.a[0].v.size for y in loop): return False
            for i in range(to.size): env.pop((to.store, 'byte', to.lo + i), None)
            env[to.store, to.lo] = None
            if x.store.startswith('<'): kept.append((x, set(wrote)))
            return True
        kept = []
        for _ in range(count):
            if not all(run(s) or foreign(s) for s in loop): return None
        if not wrote or len({a for a, _ in wrote.values()}) != 1: return None
        target = next(iter(wrote.values()))[0]

        def local(k):
            """The place on the stack that a pointer was set to."""
            x = next((x.a[1] for x in reversed(before) if x.k == 'set' and x.a[0].k == 'cell' and (x.a[0].v.store, x.a[0].v.lo) == k), None)
            x = strip_numbers(x) if x is not None else None
            return x.a[0].v if x is not None and x.k in ('ref', 'addr') and x.a[0].k == 'cell' else None
        homes = [local(target)] + [local(k) for k in names if k != target]
        home = homes[0] is not None

        checks = {}  # statement: places on the stack that must lie outside of the copied structs

        def apart(v, rows, i):
            if any(h is None for h in rows): return False
            checks.setdefault(i, []).extend((v, h) for h in rows if h.store == v.store)
            return True

        def there(v):
            """Is this a part of the target that has its final value already?"""
            h = homes[0]
            return h is not None and h.store == v.store and all(b in wrote for b in range(v.lo - h.lo, v.lo - h.lo + v.size))

        def aside(s, i):
            """Has this statement nothing to do with the copy around it?"""
            if s.k != 'set' or s.a[0].k != 'cell' or effects(s.a[1]) or s.a[0].v.store.startswith('<') and (len(homes) < 2 or not apart(s.a[0].v, homes, i)): return False
            if (s.a[0].v.store, s.a[0].v.lo) in names or any(env.get((s.a[0].v.store, k)) for k in range(0, 16, 4)): return False
            for n in nodes(s.a[1]):
                if n.k == 'cell' and (n.v.store.startswith('<') and not there(n.v) and not apart(n.v, homes[:1], i) or env.get((n.v.store, n.v.lo))): return False
                if n.k in ('load', 'statics') and not (home and n.k == 'load' and (n.a[0].c or '').endswith('*') and not self.w.is_struct(n.a[0].c[:-1]) and not (n.a[0].c in RAW or n.a[0].c[:-1] in RAW)): return False
            for i in range(s.a[0].v.size): env.pop((s.a[0].v.store, 'byte', s.a[0].v.lo + i), None)
            return True
        for v, done in kept:  # it may look at a part of the copy that is finished
            h = homes[0]
            if not (h is not None and h.store == v.store and all(b in done for b in range(v.lo - h.lo, v.lo - h.lo + v.size))) and not apart(v, homes[:1], -1): return None
        used, others = 0, set()
        for i, s in enumerate(after):
            if run(s): used = i + 1
            elif aside(s, i): others.add(i)
            else: break
        to, total = next(iter(wrote.values()))[0], len(wrote)
        source = {b[0] for _, b in wrote.values() if b}
        if len(source) != 1 or set(wrote) != set(range(total)): return None
        if any(i < used and v.lo + v.size > h.lo and v.lo < h.lo + total for i, rows in checks.items() for v, h in rows): return None
        source = source.pop()
        if source == to or any(b != (source, i) for i, (_, b) in wrote.items()): return None

        def start(k):  # the pointer as it was before the loop
            return clone(next(n for s in loop for x in s.a for n in nodes(x) if n.k == 'cell' and (n.v.store, n.v.lo, n.v.size) == (*k, 8)))
        a, b = start(to), start(source)
        c = next((t for t in (x.c[:-1] for x in (a, b)) if self.w.is_struct(t) and size(t) == total), 'undefined1[%d]' % total)
        out = [N('set', [N('load', [a], (0, (), total), c), N('load', [b], (0, (), total), c)], None, c)]
        step = {k: env[k][1] for k in (to, source) if env.get(k)}
        for k in (to, source):  # what the last round leaves in the locals
            if step.get(k): out.append(N('set', [start(k), N('cast', [N('bin', [N('cast', [start(k)], None, 'longlong'), N('num', [], step[k] // count * (count - 1), 'longlong')], '+', 'longlong')], None, start(k).c)], None, start(k).c))
        out += [clone_set(s) for s in loop if s.a[0].k == 'cell']
        for s in out[1:]: s.was = 'spare'
        for i, s in enumerate(after[:used]):
            if s.a[0].k != 'cell': continue
            out.append(clone_set(s))
            if i not in others: out[-1].was = 'spare'
        return out, used

    def spared(self):
        """Drops what those locals get if nobody looks at it."""
        if any(s.k == 'set' and s.was == 'spare' for s in everything(self.body)):
            self.flow = Flow(self.body, self.size, self.w.holes)
            self.body = self.useful(self.body, 'spare')

    def unrolled(self, statements, outer=()):
        out, skip = [], 0
        for at, s in enumerate(statements):
            if skip: skip -= 1; continue
            if s.k in ('if', 'for', 'try'): s.v = tuple(self.unrolled(x, (*outer, out) if s.k != 'for' else ()) for x in s.v)
            elif s.k in ('while', 'dowhile', 'switch', 'block'): s.v = self.unrolled(s.v, (*outer, out) if s.k == 'block' else ())
            if s.k == 'dowhile' and all(x.k == 'set' and not effects(x.a[1]) for x in s.v) and s.a[0].k == 'bin' and s.a[0].v == '!=' and s.a[0].a[0].k == 'cell' and s.a[0].a[1].k == 'num' and not s.a[0].a[1].v:
                c = s.a[0].a[0].v.store
                steps = [x for x in s.v if x.a[0].k == 'cell' and x.a[0].v.store == c]
                first = next((x for rows in (out, *reversed(outer)) for x in reversed(rows) if any(y.k == 'set' and y.a[0].k == 'cell' and y.a[0].v.store == c for y in everything([x]))), None)
                if first is not None and first.k != 'set': first = None
                uses = sum(n.k == 'cell' and n.v.store == c for x in s.v for y in x.a for n in nodes(y))
                if first is not None and first.a[1].k == 'num' and len(steps) == 1 and uses == 2 and steps[0].a[1].k == 'bin' and steps[0].a[1].v == '+' and steps[0].a[1].a[1].k == 'num' and steps[0].a[1].a[1].v == -1 and 0 < first.a[1].v * len(s.v) <= 600:
                    whole = self.moved([x for x in s.v if x is not steps[0]], first.a[1].v, statements[at + 1:at + 80], out) if first.a[1].v < 64 else None
                    if whole:
                        out += whole[0]
                        skip = whole[1]
                        continue
                    for _ in range(first.a[1].v): out += [N('set', [clone(y) for y in x.a], x.v, x.c) for x in s.v if x is not steps[0]]
                    continue
            out.append(s)
        return out

    def elements(self, body):
        """A local that holds the distance of an array element from the array becomes the index of the element."""
        defs, reads_, places, mixed = {}, {}, {}, {}
        def at(n): return n.v.store, n.v.lo
        for s in everything(body):
            if s.k == 'set' and s.a[0].k == 'cell': defs.setdefault(at(s.a[0]), []).append(s)
            for i, x in enumerate(s.a):
                for n in nodes(x):
                    if n.k == 'cell': mixed.setdefault(n.v.store, set()).add((n.v.lo, n.v.lo + n.v.size))
                    if n.k == 'cell' and not (s.k == 'set' and i == 0 and n is x): reads_[at(n)] = reads_.get(at(n), 0) + 1
                    if n.k == 'load' and n.v[1] == (1,) and n.v[0] == 0 and strip_numbers(n.a[1]).k == 'cell' and (n.a[0].c or '').endswith('_array*'): places.setdefault(at(strip_numbers(n.a[1])), []).append(n)
        if not places: return
        group, copies = set(places), {}
        for v, rows in defs.items():
            for s in rows:
                y = strip_numbers(s.a[1])
                if y.k == 'cell' and v in places: copies.setdefault(at(y), []).append(v); group.add(at(y))
        while True:
            bad = {v for v in group if not defs.get(v) or reads_.get(v, 0) != len(places.get(v, ())) + len([x for x in copies.get(v, ()) if x in group])
                   or any(strip_numbers(s.a[1]).k == 'cell' and at(strip_numbers(s.a[1])) not in group or strip_numbers(s.a[1]).k not in ('cell', 'num') for s in defs[v])
                   or len({n.v[2] for n in places.get(v, ())}) > 1 or any(a < v[1] + 8 and b > v[1] and (a, b) != (v[1], v[1] + 8) for a, b in mixed[v[0]])}
            if not bad: break
            group -= bad
        for v in group:  # all of one size
            sizes = {n.v[2] for u in group for n in places.get(u, ())}
            numbers = [strip_numbers(s.a[1]) for u in group for s in defs[u] if strip_numbers(s.a[1]).k == 'num']
            if len(sizes) != 1 or any(isinstance(x.v, float) or x.v < 0x20 or (x.v - 0x20) % min(sizes) for x in numbers): return
        for x in [strip_numbers(s.a[1]) for u in group for s in defs[u] if strip_numbers(s.a[1]).k == 'num']: x.v = (x.v - 0x20) // min(sizes)
        for v in group:
            for n in places.get(v, ()): n.v = (0x20, (n.v[2],), n.v[2])

    # ---- offsets picked by a condition ----------------------------------------------------------
    def choices(self, body):
        """'*(object + (c ? 0x20 : 0x28))' reads or writes one of two fields."""
        for s in everything(body):
            for x in s.a:
                for n in nodes(x):  # (offset + array) is the same as (array + offset)
                    y = bare(n.a[1]) if n.k == 'load' and n.v[1] == (1,) and strip_numbers(n.a[0]).k == 'cell' else None
                    if y is not None and y.k == 'addr' and y.a[0].k == 'load' and not y.a[0].v[1] and not strip_numbers(n.a[0]).c.endswith('*'): n.a, n.v = [y.a[0].a[0], n.a[0]], (n.v[0] + y.a[0].v[0], (1,), n.v[2])
        self.elements(body)

        def index(n):
            """The local a load adds as it is."""
            return n.a[1].v.store if n.k == 'load' and n.v[1] == (1,) and strip_numbers(n.a[1]).k == 'cell' and n.a[1].k == 'cell' else strip_numbers(n.a[1]).v.store if n.k == 'load' and n.v[1] == (1,) and strip_numbers(n.a[1]).k == 'cell' else None
        defs, uses, used = {}, {}, {}
        for s in everything(body):
            if s.k == 'set' and s.a[0].k == 'cell' and s.a[0].v.store != '<frame>': defs.setdefault(s.a[0].v.store, []).append(s.a[1])
            for i, x in enumerate(s.a):
                under = {id(n.a[0]) for n in nodes(x) if n.k in ('ref', 'addr')}  # an address is taken apart later
                for n in nodes(x):
                    if n.k == 'cell' and not (s.k == 'set' and i == 0 and n is x): uses[n.v.store] = uses.get(n.v.store, 0) + 1
                    if id(n) not in under and index(n): used[index(n)] = used.get(index(n), 0) + 1
        found = {v: sorted({int(x.v) for x in rows}) for v, rows in defs.items() if used.get(v) and used[v] == uses.get(v) and all(x.k == 'num' and x.v >= 8 for x in rows)}
        found = {v: rows for v, rows in found.items() if 1 <= len(rows) <= 4}
        if not found: return body

        def pick(n, how):
            v = index(n)
            read = lambda off: N('load', [clone(n.a[0])], (n.v[0] + off, (), n.v[2]), n.c)
            if v in how:
                c, a, b = how[v]
                return N('cond', [c, read(a), read(b)], None, n.c)
            out = read(found[v][-1])
            for off in found[v][-2::-1]: out = N('cond', [N('bin', [clone(n.a[1]), N('num', [], off, 'int')], '==', 'bool'), read(off), out], None, n.c)
            return out

        def change(n, how):
            n.a = [change(x, how) for x in n.a]
            return pick(n, how) if index(n) in found else n

        def const(s):
            """(local, number) of 'local = number;' as the only statement."""
            return (s[0].a[0].v.store, int(s[0].a[1].v)) if len(s) == 1 and s[0].k == 'set' and s[0].a[0].k == 'cell' and s[0].a[0].v.store in found else (None, 0)

        def sweep(statements):
            out, how, gone = [], {}, 0
            for i, s in enumerate(statements):
                now, how = how, {}
                if s.k == 'if' and not effects(s.a[0]):
                    (v, a), (w, b) = const(s.v[0]), const(s.v[1])
                    start = 1
                    if v and not s.v[1] and i and const(statements[i - 1:i])[0] == v: w, b, start = v, const(statements[i - 1:i])[1], 2
                    if v and w == v and uses[v] == 1 and len(defs[v]) == 2 and i + 1 < len(statements) and any(index(n) == v for x in statements[i + 1].a for n in nodes(x)):
                        del out[len(out) - start + 1:]
                        how = {v: (s.a[0], a, b)}
                        continue
                target = s.a[0] if s.k == 'set' else None
                if target is not None and index(target) in found and not effects(s.a[1]):
                    v = index(target)
                    rows = [(N('bin', [clone(target.a[1]), N('num', [], off, 'int')], '==', 'bool'), off) for off in found[v]]
                    if v in now: rows = [(now[v][0], now[v][1]), (None, now[v][2])]
                    write = lambda off: N('set', [N('load', [clone(target.a[0])], (target.v[0] + off, (), target.v[2]), target.c), clone(s.a[1])], s.v, s.c)
                    last = [write(rows[-1][1])]
                    for c, off in rows[-2::-1]: last = [N('if', [c], ([write(off)], last))]
                    out += last
                    continue
                s.a = [change(x, now) for x in s.a]
                if s.k in ('if', 'for', 'try'): s.v = tuple(sweep(x) for x in s.v)
                elif s.k in ('while', 'dowhile', 'switch', 'block'): s.v = sweep(s.v)
                out.append(s)
            return out
        return sweep(body)

    # ---- boxes ----------------------------------------------------------------------------------
    def boxes(self, body):
        """Boxed values: 'unbox' gets the type its check names, and boxes built on the stack become ordinary ones."""
        VALUE = 16
        known, stack, taken = {}, {}, set()

        def key(x):
            x = bare(x)
            return (x.v.store, x.v.lo) if x.k == 'cell' else None

        def element(n):
            """x in x->klass->element_class"""
            n = bare(n)
            if n.k != 'load' or n.v[0] != 0x40 or len(n.a) != 1: return None
            b = bare(n.a[0])
            return b if b.k == 'class' else b.a[0] if b.k == 'load' and b.v == (0, (), 8) else None

        def check(c):
            if c.k != 'bin' or c.v not in ('==', '!='): return None
            a, b = element(c.a[0]), element(c.a[1])
            if a is None or b is None: return None
            if a.k == 'class': a, b = b, a
            return (key(a), b.v) if b.k == 'class' and a.k != 'class' else None

        def change(n):
            n.a = [change(x) for x in n.a]
            if n.k == 'bin' and n.v == '+' and bare(n.a[0]).k == 'class' and n.a[1].k == 'num' and n.a[1].v == 0x20: return N('typeref', [], bare(n.a[0]).v, n.c)
            if n.k == 'sub' and strip_numbers(n.a[0]).k in ('method', 'null'): return N('num', [], 0, n.c)  # left over in a register
            if n.k == 'unbox' and n.v is None and key(n.a[0]) in known: n.v = known[key(n.a[0])]
            if n.k in ('ref', 'addr') and n.a[0].k == 'cell' and (n.a[0].v.store, n.a[0].v.lo) in stack:
                (store, lo), t = (n.a[0].v.store, n.a[0].v.lo), stack[n.a[0].v.store, n.a[0].v.lo]
                taken.add((store, lo))
                size, c = self.w.size(t), self.w.native.ctype(t).lstrip('=')
                return N('box', [N('cell', [], Access(store, lo + VALUE, size, t if self.w.is_struct(c) else None, True, False, c), c)], t, 'Object*')
            return n

        def sweep(statements):
            out = []
            for s in statements:
                taken.clear()
                s.a = [change(x) for x in s.a]
                for x in taken: stack.pop(x, None)  # every use builds its own box
                if s.k == 'if':
                    found = check(s.a[0])
                    if found and found[0]:
                        bad, good = s.v if s.a[0].v == '!=' else s.v[::-1]
                        if len(bad) == 1 and bad[0].k == 'badcast':
                            known[found[0]] = found[1]
                            out += sweep(good)
                            continue
                    s.v = tuple(sweep(x) for x in s.v)
                elif s.k in ('while', 'dowhile', 'switch', 'block'): s.v = sweep(s.v)
                elif s.k in ('for', 'try'): s.v = tuple(sweep(x) for x in s.v)
                if s.k == 'set' and s.a[0].k == 'cell' and s.a[0].v.size == 8:
                    v, x = s.a[0].v, strip_numbers(s.a[1])
                    if x.k == 'class' and self.w.is_value(x.v):
                        stack[v.store, v.lo] = x.v
                        continue
                    if (v.store, v.lo - 8) in stack and (x.k == 'null' or x.k == 'num' and int(x.v) in (0, -1, 0xFFFFFFFFFFFFFFFF)): continue
                    if x.k == 'unbox' and x.v is not None:  # a copy of the value serves as well as a pointer into the box
                        c = self.w.native.ctype(x.v).lstrip('=')
                        name, size = self.normal.temp(c), self.w.size(x.v)
                        agg = x.v if self.w.is_struct(c) else None
                        out.append(N('set', [self.normal.cell(name, size, c, agg, True), N('unboxed', x.a, x.v, c)], None, c))
                        s.a[1] = N('addr', [self.normal.cell(name, size, c, agg)], None, c + '*')
                out.append(s)
            return out
        return sweep(body)

    def solve(self):
        limit = 0
        for _ in range(60):
            self.flow = Flow(self.body, self.size, self.w.holes)
            if not _ and not self.sig.static and self.param:  # C# cannot assign to 'this'
                this = next(iter(self.param))
                if any(s.k == 'set' and s.a[0].k == 'cell' and s.a[0].v.var.param == this for s in everything(self.body)):
                    c = 'undefined8'
                    for s in everything(self.body):
                        for x in s.a:
                            for n in nodes(x):
                                if n.k == 'cell' and n.v.store == this: n.v.store, c = '__self', n.c or c
                    self.body.insert(0, N('set', [self.normal.cell('__self', 8, c, None, True), self.normal.cell(this, 8, c)], None, c))
                    continue
            self.infer()
            self.rounds = _
            size = sum(1 for s in everything(self.body) for x in s.a for y in nodes(x))
            limit = max(limit, 10 * size + 5000) if _ < 2 else limit
            if size > limit: raise Failure('grows without end')
            if self.separate() or self.resized(): continue
            if self.constants() or self.direct(): continue
            if self.addresses(): self.body = self.choices(self.body); continue
            if self.classes() or self.pointer_calls() or self.trimmed() or self.widen() or self.picked() or self.local_pointers() or self.either() or self.halved() or self.split(): continue
            if self.padding() or self.surplus(): continue
            return self.freeze()
        raise Failure('does not settle')

    def resized(self):
        """Once a struct is known, code that several structs share works on that one."""
        w, changed = self.w, False
        for s in everything(self.body):
            for x in s.a:
                for n in nodes(x):
                    if n.k != 'cell' or not n.v.options: continue
                    v = n.v.var
                    if not v.type or v.type[0] != 'def' or n.v.lo != v.lo or not w.is_value(v.type) or n.v.size == w.size(v.type) or v.size != w.size(v.type): continue
                    if any(t[:2] == v.type[:2] for t in n.v.options) and any(a.agg == v.type for a in v.accesses):
                        n.v.size, n.v.guess, n.c, changed = v.size, v.type, w.native.ctype(v.type).lstrip('='), True
                        n.v.c = n.c
        return changed

    def separate(self):
        """New objects of several classes that end up in one local are filled in before they get there."""
        count = {}
        for s in everything(self.body):
            if s.k == 'set' and s.a[0].k == 'cell': count[s.a[0].v.var] = count.get(s.a[0].v.var, 0) + 1
        for b in self.blocks():
            for i, s in enumerate(b):
                if s.k != 'set' or s.a[0].k != 'cell' or s.a[0].v.size != 8: continue
                v, x = s.a[0].v.var, bare(s.a[1])
                if x.k != 'new0' or count[v] < 2 or v.param or not v.type or v.type == x.v: continue
                last, found = i, []
                for j in range(i + 1, len(b)):
                    y = b[j]
                    inside = list(everything([y]))
                    if y.k in LEAVE + ('label', 'case', 'default') or any(z.k == 'set' and z.a[0].k == 'cell' and z.a[0].v.var is v for z in inside): break
                    cells = [n for z in inside for a in z.a for n in nodes(a) if n.k == 'cell' and n.v.var is v]
                    if cells: found += cells; last = j
                if not found: continue
                c = s.a[0].c
                name = self.normal.temp(c)
                old = s.a[0]
                s.a[0] = self.normal.cell(name, 8, c, None, True)
                for n in found: n.v = Access(name, 0, 8, None, n.v.use, n.v.define, n.v.c)
                b.insert(last + 1, N('set', [old, self.normal.cell(name, 8, c)], None, c))
                return True
        return False

    def zeros(self, statements):
        """Neighbouring fields that are cleared with overlapping writes are cleared once."""
        out, run = [], []

        def flush():
            rows = sorted(run, key=lambda s: s.a[0].v[0])
            groups, end = [], None
            for s in rows:
                lo, size = s.a[0].v[0], s.a[0].v[2]
                if end is None or lo > end: groups.append([])
                groups[-1].append(s)
                end = max(end or 0, lo + size)
            for g in groups if len(groups) < len(rows) else [run]: join([s for s in run if any(s is x for x in g)])
            run.clear()

        def join(run):
            spans = [(s.a[0].v[0], s.a[0].v[0] + s.a[0].v[2]) for s in run]
            lo, hi = min((a for a, _ in spans), default=0), max((b for _, b in spans), default=0)
            covered = {k for a, b in spans for k in range(a, b)}
            if len(run) > 1 and (len(covered) < sum(b - a for a, b in spans) or any(a % 8 for a, b in spans if b - a == 8)) and len(covered) == hi - lo:
                n = run[0].a[0]
                out.append(N('set', [N('load', n.a, (lo, (), hi - lo), 'undefined1[%d]' % (hi - lo)), N('zero', [], hi - lo, 'undefined1[%d]' % (hi - lo))], None, ''))
            else: out.extend(run)
        for s in statements:
            if lists(s): s.v = tuple(self.zeros(x) for x in s.v) if isinstance(s.v, tuple) else self.zeros(s.v)
            t, x = (s.a[0], strip_numbers(s.a[1])) if s.k == 'set' else (None, None)
            fits = t is not None and t.k == 'load' and not t.v[1] and (x.k == 'null' or x.k == 'num' and x.v == 0) and not effects(t.a[0])
            if run and not (fits and same(bare(t.a[0]), bare(run[0].a[0].a[0]))): flush()
            if fits: run.append(s)
            else: out.append(s)
        flush()
        return out

    def direct(self):
        """Reading through the address of a local or field is reading that local or field."""
        changed = False

        def change(n):
            nonlocal changed
            n.a = [change(x) for x in n.a]
            if n.k != 'load' or bare(n.a[0]).k not in ('addr', 'ref') or n.v[1]: return n
            x, (off, _, size) = bare(n.a[0]).a[0], n.v
            if x.k == 'cell':
                changed = True
                return N('cell', [], Access(x.v.store, x.v.lo + off, size, self.w.types[n.c] if self.w.is_struct(n.c) else None, True, False, n.c), n.c)
            if x.k == 'load':
                changed = True
                return N('load', x.a, (x.v[0] + off, x.v[1], size), n.c)
            return n
        for s in everything(self.body):
            s.a = [change(x) for x in s.a]
            if s.k == 'set' and s.a[0].k == 'cell' and s.a[0].v.use: s.a[0].v.use, s.a[0].v.define = False, True
        return changed

    def padding(self):
        """Bytes without a type that are only handed from local to local are what lies between the fields of a struct."""
        def room(s):
            """Does this only fill the room between the fields of a struct?"""
            if s.k != 'set' or s.a[0].k != 'cell' or effects(s.a[1]) or lists(s): return False
            a, t = s.a[0].v, s.a[0].v.var.type
            if not t or t[0] != 'def' or not self.w.is_value(t) or a.size >= a.var.size or self.w.size(t) != a.var.size: return False
            holes = self.w.holes(t)
            return bool(holes) and all(i in holes for i in range(a.lo - a.var.lo, a.lo - a.var.lo + a.size))
        if any(room(s) for s in everything(self.body)):
            def without(statements):
                out = []
                for s in statements:
                    if lists(s): s.v = tuple(without(x) for x in s.v) if isinstance(s.v, tuple) else without(s.v)
                    if not room(s): out.append(s)
                return out
            self.body = without(self.body)
            return True
        dead = {v for v in self.flow.vars if v.type is None and not v.param and v.size not in (1, 2, 4)}
        moves = {}
        for s in everything(self.body):
            for i, x in enumerate(s.a):
                for n in nodes(x):
                    if n.k != 'cell' or s.k == 'set' and not i and n is x: continue
                    to = s.a[0].v.var if s.k == 'set' and i and bare(x) is n and s.a[0].k == 'cell' else None
                    moves.setdefault(n.v.var, set()).add(to)
        before = 0
        while dead and before != len(dead):
            before = len(dead)
            dead = {v for v in dead if moves.get(v, set()) <= dead}
        if not dead: return False
        gone = False

        def drop(statements):
            nonlocal gone
            out = []
            for s in statements:
                if lists(s): s.v = tuple(drop(x) for x in s.v) if isinstance(s.v, tuple) else drop(s.v)
                if s.k == 'set' and s.a[0].k == 'cell' and s.a[0].v.var in dead:
                    gone = True
                    if effects(s.a[1]): out.append(N('do', [s.a[1]]))
                    continue
                out.append(s)
            return out
        self.body = drop(self.body)
        return gone

    def constants(self):
        """Locals that only ever hold one method or class are written as that."""
        defs, changed = {}, False
        for s in everything(self.body):
            if s.k == 'set' and s.a[0].k == 'cell': defs.setdefault(s.a[0].v.var, []).append(bare(s.a[1]))
        known = {v: rows[0] for v, rows in defs.items() if not v.param and v.size == 8 and all(x.k in ('method', 'class', 'typeref') and (x.k, x.v) == (rows[0].k, rows[0].v) for x in rows)}

        given = {id(s.a[0].v): bare(s.a[1]) for s in everything(self.body) if s.k == 'set' and s.a[0].k == 'cell' and s.a[0].v.size == 8 and bare(s.a[1]).k in ('statics', 'class', 'typeref')}

        def change(n):
            nonlocal changed
            if n.k == 'cell' and n.v.use and not n.v.define and n.v.size == 8:
                if n.v.var in known: changed = True; return clone(known[n.v.var])
                came = self.flow.reaching.get(id(n.v), ())
                if len(came) == 1 and next(iter(came)) in given: changed = True; return clone(given[next(iter(came))])
            n.a = [change(x) for x in n.a]
            return n
        if known or given:
            for s in everything(self.body): s.a = [x if s.k == 'set' and not i and x.k == 'cell' else change(x) for i, x in enumerate(s.a)]
            self.memo, self.chosen, self.places = {}, {}, {}
        return changed

    def freeze(self):
        """From here on every call names one method, whatever later steps do to the expressions around it."""
        self.constants()
        idle = self.idle()
        for s in everything(self.body):
            for x in s.a:
                for n in nodes(x):
                    if n.k != 'call': continue
                    try: sig, args = self.target(n)
                    except Failure: continue
                    n.v, n.a = self.single(n, sig), args
        def sweep(statements):
            out = []
            for s in statements:
                if s.k == 'set' and s.a[0].k == 'cell' and bare(s.a[1]).k in ('method', 'class', 'typeref'): continue  # only shared code was interested in it
                if id(s) in idle: continue
                if s.k in ('if', 'for', 'try'): s.v = tuple(sweep(x) for x in s.v)
                elif s.k in ('while', 'dowhile', 'switch', 'block'): s.v = sweep(s.v)
                out.append(s)
            return out
        self.body = self.useful(sweep(self.body))
        self.memo, self.chosen, self.places = {}, {}, {}

    def idle(self): return {id(s) for s in everything(self.body) if s.k == 'do' and s.a[0].k == 'call' and s.a[0].v.empty and not any(effects(x) for x in s.a[0].a) and self.doubtful(s.a[0])}

    def doubtful(self, n):
        """Is it unclear which of the methods without any code this call was meant for? Leaving it out changes nothing."""
        try: sig, args = self.target(n)
        except Failure: return True
        if id(n) in self.fresh: return False
        if sig.static or self.fits(sig, n.a, len(args)) < 0: return True
        for x in args:
            for y in nodes(x):
                if y.k == 'cell' and (y.v.var.type is None or id(y.v) in self.flow.unset): return True
                if y.k in ('ref', 'addr') and y.a[0].k == 'cell' and y.a[0].v.size != y.a[0].v.var.size: return True
        return False

    def useful(self, body, only=None):
        """Without assignments whose value reaches nothing but other such assignments."""
        reads_, live, todo = {}, set(), []

        def note(n, out):
            for x in nodes(n):
                if x.k == 'cell': out.append(x.v.var)
        for s in everything(body):
            v = s.a[0].v.var if s.k == 'set' and s.a[0].k == 'cell' else None
            rows = todo if v is None else reads_.setdefault(v, [])
            for i, x in enumerate(s.a):
                if v is not None and i == 0: continue
                if v is None or not effects(x): note(x, rows)
                else: note(x, todo)
        while todo:
            v = todo.pop()
            if v in live: continue
            live.add(v)
            todo += reads_.get(v, ())

        def sweep(statements):
            out = []
            for s in statements:
                if s.k in ('if', 'for', 'try'): s.v = tuple(sweep(x) for x in s.v)
                elif s.k in ('while', 'dowhile', 'switch', 'block'): s.v = sweep(s.v)
                if s.k == 'set' and s.a[0].k == 'cell' and s.a[0].v.var not in live and (only is None or s.was == only) and not (s.a[0].v.var.param and self.param.get(s.a[0].v.var.param, (0, 0, ''))[2] in ('ref', 'out')):
                    if effects(s.a[1]): out.append(N('do', [s.a[1]]))
                    continue
                out.append(s)
            return out
        return sweep(body)

    # ---- places ---------------------------------------------------------------------------------
    def place(self, n):
        """(root, steps, type) of a cell or load. The type is None when several fields are covered."""
        k = id(n)
        if k not in self.places: self.nodes.append(n); self.places[k] = self._place(n)
        return self.places[k]

    def _place(self, n):
        w = self.w
        if n.k == 'cell':
            v = n.v.var
            at = n.v.lo - v.lo
            if v.type is None: return v, (), None
            if at == 0 and n.v.size == v.size: return (v,) + self.inner(n, (), v.type) if any(a.agg for a in v.accesses) else (v, (), v.type)
            if not w.is_value(v.type) or v.type[0] == 'ptr': raise Failure('part of a ' + self.names.type(v.type))
            if at == 0 and w.size(v.type) == n.v.size: return (v,) + self.inner(n, (), v.type) if any(a.agg for a in v.accesses) else (v, (), v.type)
            hit = w.descend(v.type, at, n.v.size)
            if hit is None: raise Failure('no field at %d of %s' % (at, self.names.type(v.type)))
            return (v,) + self.inner(n, tuple(('f', a, b) for a, b in hit[0]), hit[1])
        off, scales, size = n.v
        base, index = n.a[0], list(zip(n.a[1:], scales))
        hint = None
        while base.k == 'cast': hint, base = hint or base.c, base.a[0]
        if base.k == 'cell' and base.v.var.type and base.v.var.type[0] == 'statics': base = N('statics', [], base.v.var.type[1])
        if base.k == 'statics':
            hit = w.descend(None, off, size, w.statics(base.v)) if not index else None
            if hit is None: raise Failure('no static field')
            return (('static', base.v),) + self.inner(n, tuple(('f', a, b or base.v) for a, b in hit[0]), hit[1])
        t = self.typ(base)
        while t and t[0] == 'var': t = w.parent(t)
        error = None
        for kind in (t, w.tree(hint) if hint else None, w.tree(base.c) if base.c else None):
            if kind is None: continue
            try:
                steps, r = self.steps(kind, off, index, size)
                if kind != t and t is not None and t[0] != 'ptr': steps = (('cast', kind),) + steps
                return (base,) + self.inner(n, steps, r)
            except Failure as e: error = error or e
        raise error or Failure('pointer of unknown type')

    def inner(self, n, steps, t):
        """Where a struct has a single field, C's type tells whether the struct or the field is meant."""
        w = self.w
        if not t or t[0] != 'def' or not w.layout(t) or not w.is_value(t): return steps, t
        want = w.tree(n.c) if n.c not in ('longlong', 'ulonglong') else None
        if want is None or want == t: return steps, t
        path, x = [], t
        while x != want:
            rows = w.layout(x) if w.is_value(x) else []
            if len(rows) != 1 or w.size(rows[0][2]) != w.size(t):
                if w.is_reference(x) and w.is_reference(want): break
                return steps, t
            path.append(('f', rows[0][1], x))
            x = rows[0][2]
        return tuple(steps) + tuple(path), x

    def outermost(self, n):
        """The biggest struct that consists of nothing but this place."""
        if n.k not in ('cell', 'load'): return None
        try: _, steps, t = self.place(n)
        except Failure: return None
        out = t
        for s in reversed(steps):
            if s[0] != 'f' or not s[2] or not self.w.is_value(s[2]) or not t or self.w.size(s[2]) != self.w.size(t): break
            out = s[2]
        return out

    def region(self, t, off, index):
        """([(offset, size, type)] of all plain fields, start) of the thing an offset points into."""
        w = self.w
        if t[0] in ('array', 'ptr'):
            e = t[1]
            if not w.is_value(e) or any(scale % w.size(e) for _, scale in index): return None
            return [x[:3] for x in w.leaves(e)], (off - (0x20 if t[0] == 'array' else 0)) % w.size(e)
        if index or t[0] != 'def': return None
        if w.is_value(t): return [x[:3] for x in w.leaves(t)], off
        rows = [x[:3] for o, _, ft, _ in w.layout(t) for x in (w.leaves(ft, o) if w.is_value(ft) else [(o, 8, ft)])]
        end = max((o + (w.size(ft) if w.is_value(ft) else 8) for o, _, ft, _ in w.layout(t)), default=0)
        return (rows, off) if off < (end + 7 & -8) else None  # a class derived from this one may go on there

    def covered(self, n):
        """[(offset from n, size, type)] of the plain fields a place touches; None when unknown."""
        w = self.w
        if n.k == 'cell':
            v = n.v.var
            if not v.type or not w.is_value(v.type) or not w.layout(v.type): return None
            rows, at, size = [x[:3] for x in w.leaves(v.type)], n.v.lo - v.lo, n.v.size
        elif n.k == 'load':
            off, scales, size = n.v
            base, hint = n.a[0], None
            while base.k == 'cast': hint, base = hint or base.c, base.a[0]
            index = list(zip(n.a[1:], scales))
            if base.k == 'cell' and base.v.var.type and base.v.var.type[0] == 'statics': base = N('statics', [], base.v.var.type[1])
            if base.k == 'statics': found = ([x[:3] for o, _, ft, _ in w.statics(base.v) for x in (w.leaves(ft, o) if w.is_value(ft) else [(o, 8, ft)])], off)
            else:
                found = None
                for kind in (self.typ(base), w.tree(hint) if hint else None, w.tree(base.c) if base.c else None):
                    if kind and kind[0] not in ('class', 'statics') and found is None: found = self.region(kind, off, index)
            if found is None: return None
            rows, at = found
        else: return None
        return [(o - at, s, t) for o, s, t in rows if o < at + size and o + s > at]

    def blank(self, n): return self.covered(n) == []

    def steps(self, t, off, index, size):
        w = self.w
        if t[0] == 'array':
            if off == 0x18 and not index: return (('len',),), INT
            e = t[1]
            s = w.size(e)
            if any(scale % s for _, scale in index): raise Failure('odd array index')
            const, inner = divmod(off - 0x20, s)
            hit = w.descend(e, inner, size) if w.is_value(e) else ((), e) if inner == 0 and size == 8 else None
            if hit is None: raise Failure('no field in array element')
            return (('i', tuple((n, scale // s) for n, scale in index), const),) + tuple(('f', a, b) for a, b in hit[0]), hit[1]
        if t == STRING:
            if off == 0x10 and not index: return (('len',),), INT
            if size == 2 and off >= 0x14 and all(s == 2 for _, s in index): return (('i', tuple((n, 1) for n, _ in index), (off - 0x14) // 2),), ('prim', 3)
            raise Failure('inside a string')
        if t[0] == 'ptr':
            v = t[1]
            if not w.is_value(v):
                if off == 0 and not index and size == 8: return (('at',),), v
                raise Failure('offset from a reference')
            s = w.size(v)
            head = (('at',),)
            if index or not 0 <= off < s:
                if any(scale % s for _, scale in index): raise Failure('odd pointer index')
                const, off = divmod(off, s)
                head = (('i', tuple((n, scale // s) for n, scale in index), const),)
            hit = w.descend(v, off, size)
            if hit is None: raise Failure('no field at %d of %s' % (off, self.names.type(v)))
            return head + tuple(('f', a, b) for a, b in hit[0]), hit[1]
        if index: raise Failure('index into ' + self.names.type(t))
        if w.is_value(t):
            hit = w.descend(t, off, size)
        else:
            if off < 16: raise Failure('object header')
            hit = w.descend(None, off, size, w.layout(t)) if t[0] == 'def' else None
        if hit is None: raise Failure('no field at 0x%X of %s' % (off, self.names.type(t)))
        return tuple(('f', a, b or t) for a, b in hit[0]), hit[1]

    # ---- types ----------------------------------------------------------------------------------
    def typ(self, n):
        k = id(n)
        if k in self.memo: return self.memo[k]
        self.nodes.append(n)
        self.memo[k] = None
        try: t = self._typ(n)
        except Failure: t = None
        self.memo[k] = t
        return t

    def _typ(self, n):
        k, w = n.k, self.w
        if k in ('cell', 'load'):
            root, steps, t = self.place(n)
            if steps and steps[-1][0] == 'f' and steps[-1][1] in ('m_Buffer', 'm_Ptr') and len(steps[-1][2]) == 3 and steps[-1][2][2]: return ('ptr', steps[-1][2][2][0])  # native containers
            return t
        if k == 'statics': return ('statics', n.v)
        if k == 'class': return ('class', n.v)
        if k == 'num': return BOOL if n.c == 'bool' else None
        if k == 'text': return STRING
        if k == 'caught': return n.v
        if k in ('new0', 'newarr', 'as', 'new', 'castclass', 'unboxed'): return n.v[0] if k == 'new' else n.v
        if k == 'make': return n.v
        if k == 'vec': return n.v[1]
        if k == 'typed': return n.v
        if k == 'part': return n.v[2]
        if k == 'box': return OBJECT
        if k == 'is': return BOOL
        if k == 'call':
            s, _ = self.target(n)
            return s.returns if s.name != '.ctor' else ('prim', 1)
        if k in ('ref', 'addr'):
            t = self.typ(n.a[0])
            return ('ptr', t) if t else None
        if k == 'unbox': return ('ptr', n.v) if n.v else None
        if k == 'math': return DOUBLE if n.c == 'double' else FLOAT if n.c == 'float' else w.tree(n.c) or self.typ(n.a[0])
        if k == 'cast':
            if n.c.endswith('*'): return self.typ(n.a[0]) or w.tree(n.c)
            t = self.typ(n.a[0])
            c = w.tree(n.c)
            size = w.csize(n.c)
            if n.c in RAW and n.c not in ('int', 'uint') and t and (not w.is_value(t) or w.size(t) == size): return t
            if t and w.is_enum(t) and w.size(t) == size and n.c in ('int', 'uint', 'undefined4', 'byte'): return t
            return c or WHOLE.get(size)
        if k == 'conv': return w.tree(n.c) or WHOLE.get(w.csize(n.c))
        if k == 'cond': return self.join([self.typ(n.a[1]), self.typ(n.a[2])], None)
        if k == 'exchange': return self.typ(n.a[0])
        if k == 'un':
            if n.v == '!': return BOOL
            t = self.typ(n.a[0])
            return self.promoted(t) if t else w.tree(n.c)
        if k == 'bin':
            if n.v in ('==', '!=', '<', '>', '<=', '>=', '&&', '||'): return BOOL
            a, b = self.typ(n.a[0]), self.typ(n.a[1])
            if a == BOOL and (b == BOOL or n.a[1].k == 'num') and n.v in '&|^': return BOOL
            if n.v == '&' and BOOL in (a, b) and all(x == BOOL or x and w.size(x) == 1 for x in (a, b)): return BOOL
            if a and w.is_enum(a) and n.v in '&|^' and (b == a or n.a[1].k == 'num'): return a
            if DOUBLE in (a, b): return DOUBLE
            if FLOAT in (a, b): return FLOAT
            c = w.tree(n.c)
            if c in (FLOAT, DOUBLE): return c
            a, b = self.promoted(a), self.promoted(b)
            if n.v in ('<<', '>>'): b = a
            if n.v in ('/', '%', '>>') and self.unsigned(n): return ('prim', 11) if LONG in (a, b) or ('prim', 11) in (a, b) or w.csize(n.c) == 8 else UINT
            if a and b: return a if w.size(a) >= w.size(b) else b
            return a or b or c or WHOLE.get(w.csize(n.c))
        if k == 'concat': return WHOLE.get(sum(n.v))
        if k == 'sub': return None if n.v[1] == 4 else WHOLE.get(n.v[1])
        return None

    def promoted(self, t):
        """Arithmetic in C# happens in at least 32 bits."""
        if t is None: return None
        k = self.w.primitive(t)
        if k is None: return t if t[0] in ('ptr', 'var') else None
        if k in (2, 3, 4, 5, 6, 7): return INT
        return ('prim', k)

    def unsigned(self, n):
        """Does C do this operation without signs?"""
        return n.was if n.was is not None else self.low.unsigned(n)

    def join(self, types, hint):
        w = self.w
        types = [t for i, t in enumerate(types) if t and t not in types[:i]]
        if not types: return None
        if len(types) == 1: return types[0]
        refs = [t for t in types if w.is_reference(t)]
        if len(refs) == len(types):
            t = refs[0]
            for x in refs[1:]: t = w.common(t, x)
            if t == OBJECT and hint and any(w.derives(x, hint) for x in refs): return hint
            return t
        if refs: return refs[0]
        plain = [t[1] if t[0] == 'ptr' else t for t in types]
        if len(set(plain)) == 1: return plain[0]
        if hint in types: return hint
        for want in (FLOAT, DOUBLE):
            if want in types: return want
        enums = [t for t in types if w.is_enum(t)]
        if enums: return enums[0]
        return max(types, key=lambda t: (w.size(t), t != BOOL))

    def infer(self):
        w = self.w
        self.places, self.chosen, self.memo, self.nodes = {}, {}, {}, []
        self.fresh = self.first_calls()
        self.alone = {id(s.a[0]) for s in everything(self.body) if s.k == 'do'}  # calls whose result nobody uses
        defs, loose, bits, passed = {v: [] for v in self.flow.vars}, {v: [] for v in self.flow.vars}, {}, {}
        self.goals()
        for s in everything(self.body):
            if s.k == 'set' and s.a[0].k == 'cell' and s.a[0].v.size == s.a[0].v.var.size: defs[s.a[0].v.var].append(s.a[1])
            elif s.k == 'set' and s.a[0].k == 'cell' and bare(s.a[1]).k != 'num': bits.setdefault(s.a[0].v.var, []).append((s.a[0].v.lo - s.a[0].v.var.lo, s.a[1]))
            for x in s.a:
                for n in nodes(x):
                    if n.k == 'call':
                        for i, y in enumerate(n.a):
                            if y.k == 'ref' and y.a[0].k == 'cell' and y.a[0].v.size == y.a[0].v.var.size: loose[y.a[0].v.var].append((n, i))
                            if y.k == 'cell' and y.v.agg and y.v.size == y.v.var.size: passed.setdefault(y.v.var, []).append((n, i))
        free, again, guesses = [], [], {}
        for v in self.flow.vars:
            v.type, v.byval = None, False
            aggs = [(a.size, -abs(a.lo - v.lo), a.agg) for a in v.accesses if a.agg]
            hints = [a.c for a in v.accesses if a.c and a.c not in RAW and w.tree(a.c)]
            v.hint = w.tree(max(dict.fromkeys(hints), key=hints.count)) if hints else None
            v.stars = any((a.c or '').endswith('*') for a in v.accesses)
            if v.param in self.param: v.type = self.param[v.param][0]; continue
            exact = [self.wanted(n, i) for n, i in loose[v] if any(x.k == 'method' for x in n.a)]  # shared code says less than the method it was called for
            exact = [t[1] for t in exact if t and t[0] == 'ptr' and w.size(t[1]) == v.size]
            whole = exact or [t for s, _, t in aggs if s == v.size]
            if whole:
                v.type = max(dict.fromkeys(whole), key=lambda t: (whole.count(t), len(w.layout(t))))
                calls = [x for x in defs[v] if x.k == 'call' and (x.v.shared or any(y.k == 'method' for y in x.a))]
                if exact or not calls and v not in passed: continue
                again.append((v, v.type, calls, passed.get(v, ()) if len(whole) == len(passed.get(v, ())) else ()))  # shared code has the types of only one of its methods
                continue
            free.append(v)
            guess = [a.guess for a in v.accesses if a.guess and w.size(a.guess) == v.size]
            if guess: v.type = guesses[v] = max(guess, key=guess.count)
        for _ in range(10):
            changed = False
            self.memo, self.chosen, self.places = {}, {}, {}
            for v in free:
                types = [self.typ(x) for x in defs[v]]
                known = self.origin(v, bits[v]) if v in bits else None
                if known: types.append(known)
                if v in guesses and any(types):  # what is stored there says more
                    guesses.pop(v)
                    v.type = None
                for n, i in loose[v]:
                    t = self.wanted(n, i)
                    if t and t[0] == 'ptr': types.append(t[1])
                t = known or self.join(types, v.hint)
                if t is None: t = v.hint if v.hint and v.hint[0] != 'ptr' else None
                if t != v.type: v.type, changed = t, True
            for v, usual, calls, given in again:
                types = [t for t in list(map(self.typ, calls)) + [self.wanted(*g) for g in given] if t and w.is_value(t) and t[0] != 'ptr' and w.size(t) == v.size]
                t = usual if usual in types or not types else types[0]
                if t != v.type: v.type, changed = t, True
            if not changed: break
        missing = [v for v in free if v.type is None]
        if missing:  # nothing says what it is; the places it goes to may
            wants = {v: [] for v in missing}
            for s in everything(self.body):
                if s.k == 'set' and s.a[1].k == 'cell' and s.a[1].v.var in wants: wants[s.a[1].v.var].append(self.typ(s.a[0]))
                if s.k == 'return' and s.a and s.a[0].k == 'cell' and s.a[0].v.var in wants: wants[s.a[0].v.var].append(self.sig.returns)
                for x in s.a:
                    for n in nodes(x):
                        if n.k == 'call':
                            for i, y in enumerate(n.a):
                                z = bare(y)
                                if z.k == 'cell' and z.v.var in wants: wants[z.v.var].append(self.wanted(n, i))
            for v in missing:
                got = [t for t in wants[v] if t and (v.size == 8 or w.is_value(t)) and (not w.is_value(t) or t[0] == 'ptr' or w.size(t) == v.size)]
                v.type = got[0] if got else None if v.cuts else v.hint or WHOLE.get(v.size)
        self.memo, self.chosen, self.places = {}, {}, {}

    def origin(self, v, rows):
        """The struct that is copied into a local piece by piece."""
        w, found = self.w, set()
        for at, x in rows:
            x, t = bare(x), None
            if x.k == 'cell':
                u = x.v.var
                start = x.v.lo - u.lo - at
                if start == 0 and u.size == v.size: t = u.type
                elif u.type and w.is_value(u.type) and u.type[0] != 'ptr' and start >= 0 and w.layout(u.type):
                    hit = w.descend(u.type, start, v.size)
                    t = hit[1] if hit else None
            elif x.k == 'load':
                base, start = self.typ(bare(x.a[0])), x.v[0] - at
                if base and base[0] == 'ptr' and w.is_value(base[1]) and w.size(base[1]) == v.size and (not start or len(x.a) > 1): t = base[1]
                elif base and len(x.a) == 1 and start >= 0:
                    kind = base[1] if base[0] == 'ptr' else base
                    layout = w.statics(base[1]) if base[0] == 'statics' else w.layout(kind) if kind[0] == 'def' and (base[0] == 'def' or w.is_value(kind)) else None
                    hit = w.descend(None, start, v.size, layout) if layout else None
                    t = hit[1] if hit else None
                elif base and base[0] == 'array' and w.is_value(base[1]) and w.size(base[1]) == v.size: t = base[1]
            if t is None or not w.is_value(t) or t[0] == 'ptr' or not w.layout(t): return None
            found.add(t)
        return found.pop() if len(found) == 1 else None

    def first_calls(self):
        """{call: class} for the first call made on an object after its allocation, and on 'this' in a constructor."""
        waiting, out = {}, {}
        if self.sig.name == '.ctor' and not self.w.is_value(self.sig.owner) and self.param:
            this, parent = next(iter(self.param)), self.w.parent(self.sig.owner)
            for v in self.flow.vars:
                if v.param == this and parent: waiting[v] = parent

        def visit(statements):
            for s in statements:
                if s.k == 'set' and s.a[0].k == 'cell' and bare(s.a[1]).k == 'new0': waiting[s.a[0].v.var] = bare(s.a[1]).v
                if s.k == 'do' and s.a[0].k == 'call' and s.a[0].a:
                    x = bare(s.a[0].a[0])
                    if x.k == 'cell' and x.v.var in waiting:
                        t = waiting.pop(x.v.var)
                        if s.a[0].v.shared: out[id(s.a[0])] = t
                for x in lists(s): visit(x)
        visit(self.body)
        return out

    def goals(self):
        """Where the result of each call goes: ('set', target), ('arg', call, position) or ('return',)."""
        self.goal, self.flows = {}, {}

        def note(x, goal):
            x = bare(x)
            while x.k == 'cast': x = x.a[0]
            if x.k == 'call': self.goal[id(x)] = goal
            elif x.k == 'cell' and x.v.size == x.v.var.size: self.flows.setdefault(x.v.var, []).append(goal)
        for s in everything(self.body):
            if s.k == 'set': note(s.a[1], ('set', s.a[0]))
            elif s.k == 'return' and s.a: note(s.a[0], ('return',))
            for x in s.a:
                for n in nodes(x):
                    if n.k == 'call':
                        for i, y in enumerate(n.a): note(y, ('arg', n, i))

    def expects(self, goal, seen=()):
        """Types the places a result ends up in have."""
        if goal[0] == 'return': return [self.sig.returns]
        if goal[0] == 'arg':
            if goal[1].v.shared: return []
            t = self.wanted(goal[1], goal[2])
            return [t] if t else []
        n = goal[1]
        if n.k == 'cell' and n.v.var.param is None and n.v.size == n.v.var.size:
            if n.v.var in seen: return []
            out = [t for g in self.flows.get(n.v.var, ()) for t in self.expects(g, seen + (n.v.var,))]
            if out or not n.v.var.type or not self.w.is_value(n.v.var.type) or not self.w.layout(n.v.var.type): return out
        t = self.outermost(n)
        return [t] if t else []

    def wanted(self, n, i):
        """Type of the i-th argument of a call."""
        try: s, _ = self.target(n)
        except Failure: return None
        if not s.static:
            if i == 0: return ('ptr', s.owner) if self.w.is_value(s.owner) else s.owner
            i -= 1
        return s.params[i][0] if i < len(s.params) else None

    # ---- calls ----------------------------------------------------------------------------------
    def target(self, n):
        """(signature, arguments) of a call. Identical functions share one address, so the types decide."""
        k = id(n)
        if k not in self.chosen:
            self.nodes.append(n); r = self._target(n)
            self.chosen[k] = r
            if r: self.chosen[k] = (self.instance(*r, n), r[1])
        r = self.chosen[k]
        if r is None: raise Failure('no method fits ' + n.v.name.replace('__', '.'))
        return r

    def instance(self, s, args, n):
        """Code for all classes calls the version for 'object'. The arguments say which type it is really about."""
        w = self.w
        def vague(t): return t == OBJECT or t[0] in ('array', 'ptr') and vague(t[1]) or t[0] == 'def' and any(map(vague, t[2]))
        def fits(t, x): return w.is_reference(x) if t == OBJECT else x[:2] == t[:2] and not w.same(x, t)
        if not any(map(vague, s.own)) and not (s.static and any(map(vague, s.cls))): return s
        x = w.m.methods[s.index]
        mine = w.variables(w.m.types[x.declaring].container), w.variables(x.container)
        found, given = {}, args if s.static else args[1:]
        def match(want, have):
            if want[0] == 'var': found.setdefault(want, have)
            elif want[0] in ('array', 'ptr') and have[0] == want[0]: match(want[1], have[1])
            elif want[0] == 'def' and want[2]:
                for t in ([have] if have[0] == 'def' and have[1] == want[1] else [t for t in (*w.ancestry(have), *w.interfaces(have)) if t[0] == 'def' and t[1] == want[1]])[:1]:
                    for p, q in zip(want[2], t[2]): match(p, q)
        open_ = self.names.signature(s.index, *mine)
        for a, now, p in zip(given, s.params, open_.params):
            t = self.typ(a)
            if t and now[0] != p[0] and p[0][0] != 'var' and not w.possible(t, now[0]): match(p[0], t)
        if not found and s.returns != open_.returns and open_.returns[0] != 'var' and id(n) in self.goal:  # or the place its result goes to
            for t in self.expects(self.goal[id(n)])[:1]:
                if t[0] == 'def' and not w.same(t, s.returns): match(open_.returns, t)
        cls, own = (tuple(found[v] if vague(t) and v in found and fits(t, found[v]) else t for v, t in zip(vs, ts)) for vs, ts in zip(mine, (s.cls, s.own)))
        if s.static and s.owner[0] == self.sig.owner[0] == 'def' and s.owner[1] == self.sig.owner[1] and len(cls) == len(self.sig.cls): cls = tuple(o if t == OBJECT and o[0] == 'var' else t for t, o in zip(cls, self.sig.cls))  # a class rarely calls itself for other types
        return self.names.signature(s.index, cls if s.static else s.cls, own)

    def _target(self, n):
        items, names, w = n.v.items, self.names, self.w
        if id(n) in self.fresh:  # empty constructors share their code with every other empty method
            t = self.fresh[id(n)]
            rows = [i for i in n.v.candidates(self.receivers(n.a[0])) if self.w.m.string(self.w.m.methods[i[0]].name) == '.ctor' and not self.w.m.methods[i[0]].flags & 0x10]
            rows = [r for r in (self.bound(names.signature(*i), t, ()) for i in rows) if len(r.params) < len(n.a)]
            best = max((r for r in rows if r.owner == t), key=lambda r: self.fits(r, n.a, len(r.params) + 1), default=None) or next((r for a in self.w.ancestry(t) for r in rows if r.owner == a and not r.params), None)
            if best: return best, n.a[:len(best.params) + 1]
        given = next((x for x in reversed(n.a) if x.k == 'method'), None)
        if given:
            index, cls, own = given.v
            s = names.signature(index, cls, own)
            if len(n.a) >= len(s.params) + (not s.static) + 1 and n.a[len(s.params) + (not s.static)] is given and (any(x[0] == index for x in items) or n.v.shared):
                return s, n.a[:len(s.params) + (not s.static)]
        best, score = None, -1000
        goals = ()
        if n.v.shared:
            items = n.v.candidates(self.receivers(n.a[0]) if n.a else None)
            if id(n) in self.goal and len(items) > 1:
                self.chosen[id(n)] = None  # asked again while looking for the answer
                goals = self.expects(self.goal[id(n)])
        for index, cls, own in items:
            s = names.signature(index, cls, own)
            need = len(s.params) + (not s.static)
            if need > len(n.a): continue
            if s.cls and not s.static: s = self.bound(s, self.typ(n.a[0]), own)
            if len(items) == 1: return s, n.a[:need]
            r = self.fits(s, n.a, need) - (30 if not s.static and w.is_reference(s.owner) and not w.possible(self.typ(n.a[0]), s.owner) else 0) - (20 if s.returns == ('prim', 1) and id(n) not in self.alone else 0)
            if s.owner[0] == 'def' and (not self.w.sees(self.sig.owner[1], s.owner[1]) or self.w.p.full_name(s.owner[1]) == 'System.Runtime.CompilerServices.Unsafe'): r -= 40
            if not s.static: r += 3 * (s.name == self.sig.name) - 6 * ('.' in s.name[1:]) if s.owner[0] == 'def' or s.owner[0] == 'prim' else 0
            if s.owner[0] == 'def' and s.name.startswith('op_') and any(x[2] == s.owner for x in self.w.layout(self.sig.owner)): r += 1  # of two that fit, the one this class works with
            if goals: r += 6 if s.returns in goals else -2 if self.w.primitive(s.returns) != self.w.primitive(goals[0]) else 0
            if r > score: best, score = s, r
        if best is None: return None
        args = n.a[:len(best.params) + (not best.static)]
        t = self.typ(args[0]) if args and not best.static and self.w.is_value(best.owner) else None
        if t and t[0] == 'ptr' and t[1] != best.owner and args[0].k == 'cell' and best.owner in self.firsts(t[1]):  # a method of the first field
            size, c = self.w.size(best.owner), self.w.native.ctype(best.owner).lstrip('=')
            args = [N('addr', [N('load', [args[0]], (0, (), size), c)], None, 'void*')] + args[1:]
        return best, args

    def around(self, x):
        """The structs that begin at an address, when it is the address of the first field of a field."""
        x = bare(x)
        if x.k not in ('ref', 'addr') or x.a[0].k not in ('cell', 'load'): return []
        try: _, steps, _ = self.place(x.a[0])
        except Failure: return []
        out = []
        for s in reversed(steps):
            if s[0] != 'f' or not s[2] or not self.w.is_value(s[2]): break
            first = min(self.w.layout(s[2]), key=lambda r: r[0], default=None)
            if not first or first[1] != s[1]: break
            out.append(s[2])
        return out

    def firsts(self, t):
        """The structs at the very beginning of a struct."""
        out = []
        while t and t[0] == 'def' and self.w.is_value(t) and self.w.layout(t) and len(out) < 8:
            r = min(self.w.layout(t), key=lambda r: r[0])
            if r[0] or not self.w.is_value(r[2]): break
            t = r[2]
            out.append(t)
        return out

    def receivers(self, x):
        """Type definitions that a value has methods of."""
        t = self.typ(x)
        outside = [a[1] for a in self.around(x) if a[0] == 'def']
        while t and t[0] == 'ptr': t = t[1]
        if not t or t[0] in ('statics', 'class'): return None
        outside += [d for d in map(self.w.number, self.firsts(t)) if d is not None]
        return [a[1] for a in self.w.ancestry(t) + list(self.w.interfaces(t)) if a[0] == 'def'] + outside + [self.w.by_name['System.Object`0']]

    def bound(self, s, t, own):
        """The method with the class arguments its receiver has."""
        while t and t[0] == 'ptr': t = t[1]
        if not t: return s
        d = s.owner[1] if s.owner[0] == 'def' else None
        for a in self.w.ancestry(t) + (list(self.w.interfaces(t)) if d is not None and self.m_flags(d) & 0x20 else []):
            if a[0] == 'def' and a[1] == d: return self.names.signature(s.index, a[2], own)
        return s

    def m_flags(self, d): return self.w.m.types[d].flags

    def fits(self, s, args, need):
        w, score = self.w, 0
        wants = ([('ptr', s.owner) if w.is_value(s.owner) else s.owner] if not s.static else []) + [p[0] for p in s.params]
        for i, (x, want) in enumerate(zip(args, wants)):
            t = self.typ(x)
            first = i == 0 and not s.static
            if bare(x).k == 'cell' and x.k != 'cell': x = bare(x) if id(bare(x).v) in self.flow.unset else x
            if x.k == 'cell' and (x.v.store.startswith(('in_', 'unaff_', 'extraout_')) or x.v.use and id(x.v) in self.flow.unset): score -= 30  # nobody set it
            elif x.k in ('null', 'num') and not t:
                score += -4 if first else (1 if (x.k == 'null') == (w.is_reference(want) or want[0] == 'ptr') else -1)
            elif t is None: continue
            elif t == want: score += 8 if first else 4
            elif first and want[0] == 'ptr' and want[1] in self.around(x): score += 7
            elif want == self.outermost(x) and want != t: score += 5
            elif t[0] == 'ptr' and t[1] == want or want[0] == 'ptr' and want[1] == t: score += 3
            elif t[0] == 'ptr' and want[0] == 'ptr' and w.is_value(want[1]) and w.leaves(want[1]) and w.leaves(want[1])[0][2] == t[1]: score += 2  # a struct known only by its first field
            elif w.is_reference(t) and w.is_reference(want): score += (3 if want != OBJECT else 1) if w.derives(t, want) else -1 if w.derives(want, t) else -9
            elif w.is_value(t) and w.is_value(want): score += 1 if w.size(t) == w.size(want) and not (w.layout(t) or w.layout(want)) else -4
            else: score -= 9
        if s.name == '.ctor' and args and self.typ(args[0]) not in (s.owner, ('ptr', s.owner)): score -= 6
        for i, x in enumerate(args[need:]):  # after the parameters comes the method itself, then whatever registers held
            if x.k == 'method' or x.k == 'null' and i == 0: score += 1
            elif bare(x).k == 'cell' and id(bare(x).v) in self.flow.unset: pass
            else: score -= 2 if i else 1
        return score

    def pointer_calls(self):
        """Virtual, interface and delegate calls get their method back."""
        changed, pointers, stuck = False, {}, []  # what is stuck may become clear once the other calls are known
        for s in everything(self.body):
            if s.k == 'set' and s.a[0].k == 'cell': pointers.setdefault(s.a[0].v.var, []).append(bare(s.a[1]))

        def change(n):
            nonlocal changed
            for i, x in enumerate(n.a): n.a[i] = change(x)
            if n.k == 'icall':
                kind, slot = n.v
                t = self.w.m.types[kind[1]]
                index = next((i for i in range(t.methodStart, t.methodStart + t.methodCount) if self.w.m.methods[i].slot == slot), None)
                if index is None: raise Failure('interface method')
                changed = True
                return self.known(index, kind[2], n.a)
            if n.k == 'load' and len(n.a) == 1 and n.v[0] >= self.w.vtable and (n.v[0] - self.w.vtable) % 16 == 8 and bare(n.a[0]).k == 'load' and bare(n.a[0]).v == (0, (), 8):
                t = self.typ(bare(n.a[0]).a[0])
                r = self.virtual(t, (n.v[0] - self.w.vtable) // 16) if t else None
                if r is None: return n
                changed = True
                return N('method', [], (r[0], tuple(r[1]), ()), 'MethodInfo*')
            if n.k == 'vcall':
                t = self.typ(n.a[0])
                r = self.virtual(t, n.v) if t else None
                if r is None: stuck.append(Failure('virtual call on an unknown type')); return n
                changed = True
                return self.known(r[0], r[1], n.a)
            if n.k != 'pcall': return n
            f, args = bare(n.a[0]), n.a[1:]
            if f.k == 'cell' and len(pointers.get(f.v.var, ())) == 1 and pointers[f.v.var][0].k == 'load': f = clone(pointers[f.v.var][0])
            if f.k != 'load' or len(f.a) != 1: stuck.append(Failure('call through a pointer', repr(n)[:400])); return n
            holder, off = bare(f.a[0]), f.v[0]
            if args and holder.k == 'cell' and off >= self.w.vtable:  # the class came out of a branch; the receiver is still the first or second argument
                x = next((x for x in args[:2] if self.w.is_reference(self.typ(x))), None)
                if x is not None: holder = N('load', [x], (0, (), 8), '')
            if holder.k == 'load' and holder.v == (0, (), 8) and off >= self.w.vtable and (off - self.w.vtable) % 16 == 0:
                t = self.typ(holder.a[0])
                r = self.virtual(t, (off - self.w.vtable) // 16) if t else None
                if r is None: stuck.append(Failure('virtual slot %d of %s' % ((off - self.w.vtable) // 16, self.names.type(t)) if t else 'virtual call on an unknown type')); return n
                changed = True
                return self.known(r[0], r[1], args, holder.a[0])
            t = self.typ(holder)
            if off == 0x18 and self.w.is_delegate(t):
                d = self.w.m.types[t[1]]
                index = next(i for i in range(d.methodStart, d.methodStart + d.methodCount) if self.w.m.string(self.w.m.methods[i].name) == 'Invoke')
                at = next((i for i, x in enumerate(args[:2]) if bare(x).k == 'load' and same(bare(bare(x).a[0]), holder)), None)
                if at is None: raise Failure('delegate call')
                args[at] = holder
                changed = True
                return self.known(index, t[2], args, holder)
            stuck.append(Failure('call through a pointer', repr(n)[:400]))
            return n
        for s in everything(self.body):
            for i, x in enumerate(s.a): s.a[i] = change(x)
        if stuck and not changed: raise stuck[0]
        for s in everything(self.body):
            if s.k == 'do' and s.a[0].k == 'filled':
                s.k, s.a = 'set', s.a[0].a

        def sweep(statements):
            out = []
            for s in statements:
                if s.k in ('if', 'for', 'try'): s.v = tuple(sweep(x) for x in s.v)
                elif s.k in ('while', 'dowhile', 'switch', 'block'): s.v = sweep(s.v)
                if s.k == 'set' and bare(s.a[1]).k == 'filled':  # returns the address of the buffer it filled
                    buffer, call = bare(s.a[1]).a
                    out.append(N('set', [buffer, call], None, call.c))
                    again = clone(buffer)
                    if again.k == 'cell': again.v.use, again.v.define = True, False
                    s.a[1] = N('addr', [again], None, call.c + '*')
                out.append(s)
            return out
        if changed: self.body = sweep(self.body)
        for s in everything(self.body):
            for x in s.a:
                if any(n.k == 'filled' for n in nodes(x)): raise Failure('returned buffer in a value')
        return changed

    def virtual(self, t, slot):
        w = self.w
        while t[0] == 'var': t = w.parent(t)
        if t in (OBJECT, STRING) or t[0] in ('array', 'marray'):
            t = ('def', w.by_name['System.String`0' if t == STRING else 'System.Object`0' if t == OBJECT else 'System.Array`0'], ())
        if t[0] != 'def': return None
        table = w.native.vtable(t)
        if slot >= len(table) or table[slot] < 0:  # abstract methods have no entry
            for a in w.ancestry(t):
                d = w.definition(a)
                for i in range(d.methodStart, d.methodStart + d.methodCount) if d and d.methodCount else ():
                    if w.m.methods[i].slot == slot and w.m.methods[i].flags & 0x40: return i, a[2]
            return None
        d = w.m.methods[table[slot]].declaring
        for a in w.ancestry(t):
            if a[0] == 'def' and a[1] == d: return table[slot], a[2]
        return table[slot], ()

    def known(self, index, cls, args, receiver=None):
        s = self.names.signature(index, tuple(cls))
        c = self.w.native.ctype(s.returns).lstrip('=')
        big = self.w.is_struct(c) and self.w.csize(c) not in (1, 2, 4, 8)
        if big and args and args[0].k == 'ref' and args[0].a[0].k == 'cell' and args[0].a[0].v.size < self.w.csize(c):
            a = args[0].a[0].v
            a.size, a.agg, a.c, args[0].a[0].c, args[0].c = self.w.csize(c), s.returns, c, c, c + '*'
        if big and receiver is not None and len(args) > 1 and args[0].k == 'ref' and not same(args[0], receiver) and args[0].a[0].k == 'cell':  # the buffer of the result
            a = args[0].a[0].v
            if a.size != self.w.csize(c): a.size, a.agg, a.c = self.w.csize(c), s.returns, c; args[0].a[0].c = c
        fn = Function('%s__%s' % (self.names.type(s.owner), s.name), c, [], [(index, tuple(cls), ())])
        for x, (t, mode, _) in zip([bare(y) for y in args[len(args) - len(s.params) - 1 if args and bare(args[-1]).k in ('null', 'method', 'load') and len(args) > len(s.params) + 1 else 1:]], s.params):  # structs travel by address
            pc = self.w.native.ctype(t[1] if mode else t).lstrip('=')
            if x.k == 'ref' and x.a[0].k == 'cell' and self.w.is_struct(pc) and (x.a[0].v.size < self.w.csize(pc) or x.a[0].v.size == self.w.csize(pc) and x.a[0].v.agg != (t[1] if mode else t)) and self.w.csize(pc) not in (1, 2, 4, 8):
                a = x.a[0].v
                a.size, a.agg, a.c = self.w.csize(pc), t[1] if mode else t, pc
        if big and receiver is not None and len(args) > 1 and args[0].k == 'ref' and not same(args[0], receiver):
            call = N('call', args[1:], fn, c)
            buffer = args[0].a[0]
            if buffer.k == 'cell': buffer.v.use, buffer.v.define = False, True
            return N('filled', [buffer, call])
        return N('call', args, fn, c)

    # ---- addresses of fields --------------------------------------------------------------------
    def addresses(self):
        """A local that holds the address of one field or element is replaced by that place."""
        defs, lists_, single = {}, {}, {}

        def visit(statements):
            for i, s in enumerate(statements):
                if s.k == 'set' and s.a[0].k == 'cell': defs.setdefault(s.a[0].v.var, []).append((statements, i, s))
                for x in lists(s): visit(x)
        visit(self.body)
        uses = {}
        for s in everything(self.body):
            for i, x in enumerate(s.a):
                for n in nodes(x):
                    if n.k == 'cell' and not (s.k == 'set' and i == 0 and n is x): uses.setdefault(n.v.var, []).append(n)
        for v, rows in defs.items():
            if v.param or v.size != 8 or len(rows) != 1 or v.lo and v.store == '<frame>' and any(n.v.define for n in uses.get(v, ())): continue
            x = bare(rows[0][2].a[1])
            if x.k in ('addr', 'ref') and x.a[0].k == 'load' and not effects(x) and uses.get(v) and not any(n.v.size != 8 or n.v.define for n in uses[v]): single[v] = x.a[0]
        for v in list(single):  # a pointer that walks on in a loop stays one
            seen, todo = set(), [bare(single[v].a[0])]
            while todo:
                n = todo.pop()
                while n.k in ('addr', 'ref', 'load', 'cast'): n = n.a[0]
                if n.k != 'cell' or n.v.var in seen: continue
                seen.add(n.v.var)
                todo += [y[2].a[1] for y in defs.get(n.v.var, ())]
            if v in seen: del single[v]
        if not single: return False
        for v in list(single):  # one at a time: an address may build on another one
            if any(n.k == 'cell' and n.v.var in single and n.v.var is not v for n in nodes(single[v])): del single[v]
        done = False
        for v, x in single.items():
            statements, i, s = defs[v][0]
            i = next(k for k, y in enumerate(statements) if y is s)
            mine = {id(n) for n in uses[v]}
            left = len(mine)
            rest = []
            for y in statements[i + 1:]:  # as far as the last use
                if not left: break
                rest.append(y)
                left -= sum(id(n) in mine for z in everything([y]) for a in z.a for n in nodes(a))
            changed = {z.a[0].v.var for z in everything(rest) if z.k == 'set' and z.a[0].k == 'cell'} | {n.v.var for z in everything(rest) for a in z.a for n in nodes(a) if n.k == 'cell' and n.v.define}
            before, parts = [], []
            for k, a in enumerate(x.a):
                b = bare(a) if not k else a
                fixed = b.k in ('statics', 'num') or b.k == 'cell' and (not left and b.v.var not in changed or len(defs.get(b.v.var, ())) + bool(b.v.var.param) == 1 and not any(n.v.define for n in uses.get(b.v.var, ())))
                if not fixed:
                    c = a.c or 'undefined8'
                    size = 8 if not k or c.endswith('*') else self.w.csize(c)
                    name = self.normal.temp(c)
                    before.append(N('set', [self.normal.cell(name, size, c, None, True), a], None, c))
                    a = self.normal.cell(name, size, c)
                parts.append(a)
            place = N('load', parts, x.v, x.c)
            statements[i:i + 1] = before

            def change(n):
                if n.k == 'load' and bare(n.a[0]).k == 'cell' and id(bare(n.a[0])) in mine:
                    off, scales, size = n.v
                    return N('load', [clone(a) for a in place.a] + [change(a) for a in n.a[1:]], (place.v[0] + off, place.v[1] + scales, size), n.c)
                if n.k == 'cell' and id(n) in mine: return N('addr', [clone(place)], None, n.c or place.c + '*')
                n.a = [change(a) for a in n.a]
                return n
            for y in everything(self.body): y.a = [change(a) for a in y.a]
            done = True
        return done

    # ---- class pointers -------------------------------------------------------------------------
    def classes(self):
        """Locals holding an object's class are written as reads of it, then inlined type tests are recognised."""
        defs = {}
        for s in everything(self.body):
            if s.k == 'set' and s.a[0].k == 'cell': defs.setdefault(s.a[0].v.var, []).append(bare(s.a[1]))
        known = {}
        for v, rows in defs.items():
            if v.param or v.size != 8 or any(x.k != 'load' or x.v != (0, (), 8) or bare(x.a[0]).k != 'cell' for x in rows): continue
            if any(not same(x, rows[0]) for x in rows): continue
            t = self.typ(rows[0].a[0])
            if t and self.w.is_reference(t): known[v] = rows[0]
        changed = False
        count = {}
        for s in everything(self.body):
            for x in s.a:
                for n in nodes(x):
                    if n.k == 'cell': count[n.v.var] = count.get(n.v.var, 0) + 1

        def into(s): return s.a[0].v.var if s.k == 'set' and s.a[0].k == 'cell' and s.v != 'ref' and s.a[0].v.size == s.a[0].v.var.size else None

        def truth(n): return bool(bare(n).v) if bare(n).k == 'num' and bare(n).v in (0, 1) else None

        def change(n):
            nonlocal changed
            if n.k == 'cell' and n.v.use and n.v.var in known:
                changed = True
                return clone(known[n.v.var])
            n.a = [change(x) for x in n.a]
            r = self.tested(n)
            if r is not n: changed = True
            return r

        def sweep(statements):
            nonlocal changed
            out = []
            for s in statements:
                if s.k == 'set' and s.a[0].k == 'cell' and s.a[0].v.var in known: changed = True; continue
                s.a = [change(x) for x in s.a]
                if s.k in ('if', 'for', 'try'): s.v = tuple(sweep(x) for x in s.v)
                elif s.k in ('while', 'dowhile', 'switch', 'block'): s.v = sweep(s.v)
                p = out[-1] if out else None
                b = into(p) if p is not None else None
                if s.k == 'if' and b is not None and not s.v[1] and len(s.v[0]) == 1 and into(s.v[0][0]) is b and b.size == 1 and any(n.k in ('is', 'shallow') for n in nodes(s.a[0])):
                    was, then = truth(p.a[1]), truth(s.v[0][0].a[1])
                    if was is not None and then is not None and was != then and not any(n.k == 'cell' and n.v.var is b for n in nodes(s.a[0])):
                        p.a[1], changed = s.a[0] if then else self.tested(N('un', [s.a[0]], '!', 'bool')), True  # b = true; if (!test) b = false;
                        continue
                if s.k == 'if' and not s.v[1]:
                    test = bare(p.a[1]) if b is not None and bare(s.a[0]).k == 'cell' and bare(s.a[0]).v.var is b else bare(s.a[0])
                    if test.k == 'is' and bare(test.a[0]).k == 'cell':
                        x = bare(test.a[0])
                        for y in s.v[0]:
                            if into(y) is not None and into(y) is not x.v.var and bare(y.a[1]).k == 'cell' and bare(y.a[1]).v.var is x.v.var: y.a[1], changed = N('castclass', [y.a[1]], test.v, y.a[1].c), True
                            elif not (y.k == 'set' and into(y) is not None and into(y) is not x.v.var): break
                    if p is not None and test.k == 'bin' and test.v == '!=' and bare(test.a[1]).k in ('null', 'num') and not bare(test.a[1]).v and into(p) is not None and bare(p.a[1]).k in ('null', 'num') and not bare(p.a[1]).v:  # v = null; if (x != null && x is T) v = (T)x;
                        rows, x = s.v[0], bare(test.a[0])
                        if len(rows) == 2 and into(rows[0]) is not None and bare(rows[0].a[1]).k == 'is' and rows[1].k == 'if' and not rows[1].v[1] and len(rows[1].v[0]) == 1 and into(rows[1].v[0][0]) is into(p) \
                                and bare(rows[1].a[0]).k == 'cell' and bare(rows[1].a[0]).v.var is into(rows[0]) and count.get(into(rows[0])) == 2:
                            y = bare(rows[1].v[0][0].a[1])
                            if y.k == 'castclass' and same(bare(y.a[0]), x) and same(bare(bare(rows[0].a[1]).a[0]), x) and x.k == 'cell' and x.v.var is not into(p):
                                p.a[1], changed = N('as', [y.a[0]], y.v, y.c), True
                                continue
                if s.k == 'if' and p is not None and p.k == 'if' and p.a[0].k == 'shallow' and not p.v[1] and not s.v[1] and len(p.v[0]) == len(s.v[0]) == 1 and p.v[0][0].k == s.v[0][0].k and p.v[0][0].v == s.v[0][0].v:
                    out.pop()
                    s.a[0] = self.tested(N('bin', [p.a[0], s.a[0]], '||', 'bool'))
                    changed = True
                if s.k == 'if' and not s.v[1] and len(s.v[0]) == 1 and s.v[0][0].k in ('badcast', 'fault') and s.a[0].k == 'un' and s.a[0].v == '!' and s.a[0].a[0].k == 'is':
                    x, t = s.a[0].a[0].a[0], s.a[0].a[0].v
                    changed = True
                    if bare(x).k == 'cell':
                        to = clone(bare(x))
                        to.v.use, to.v.define = False, True
                        out.append(N('set', [to, N('castclass' if s.v[0][0].k == 'badcast' else 'as', [x], t, x.c)], None, x.c))
                    continue
                out.append(s)
            return out
        self.body = sweep(self.body)
        return changed

    def tested(self, n):
        """Recognises comparisons with the class hierarchy that stand for 'is'."""
        def member(x, off):
            x = strip_numbers(x)
            if x.k != 'load' or x.v[0] != off or len(x.a) != 1: return None
            b = bare(x.a[0])
            return b if b.k == 'class' else b.a[0] if b.k == 'load' and b.v == (0, (), 8) else None
        if n.k == 'un' and n.v == '!' and n.a[0].k == 'un' and n.a[0].v == '!': return n.a[0].a[0]
        if n.k != 'bin': return n
        a, b = n.a
        if n.v in ('<', '>', '<=', '>='):
            x, y = member(a, self.w.runtime['depth']), member(b, self.w.runtime['depth'])
            if x is None or y is None: return n
            op = n.v
            if x.k == 'class': x, y, op = y, x, {'<': '>', '>': '<', '<=': '>=', '>=': '<='}[op]
            if y.k != 'class' or op not in ('<', '>='): return n
            return N('shallow' if op == '<' else 'deep', [x], y.v, 'bool')
        if n.v in ('==', '!='):
            for p, q in ((a, b), (b, a)):
                q, p = bare(q), bare(p)
                if q.k != 'class' or p.k != 'load' or len(p.a) != 2 and p.v[0] == 0: continue
                h = bare(p.a[0])
                if h.k == 'load' and h.v[0] == 0xC8 and bare(h.a[0]).k == 'load' and bare(h.a[0]).v == (0, (), 8):
                    r = N('is', [bare(h.a[0]).a[0]], q.v, 'bool')
                    return r if n.v == '==' else N('un', [r], '!', 'bool')
            return n
        if n.v == '||' and a.k == 'shallow' and b.k == 'un' and b.a[0].k == 'is' and b.a[0].v == a.v: return b
        if n.v == '&&' and a.k == 'deep' and b.k == 'is' and b.v == a.v: return b
        if n.v == '&&' and b.k == 'deep' and a.k == 'bin' and a.v == '&&': return n
        return n

    def trimmed(self):
        """What registers happened to hold is no argument of a constructor."""
        changed = False
        for s in everything(self.body):
            for x in s.a:
                for n in nodes(x):
                    if n.k == 'call' and id(n) in self.fresh and len(n.a) > 1:
                        try: _, args = self.target(n)
                        except Failure: continue
                        if len(args) < len(n.a) and any(y.k == 'cell' for y in n.a[len(args):]): n.a, changed = list(args), True
        return changed

    def surplus(self):
        """What registers happened to hold goes to no parameter: once a method is known, only its arguments count as read."""
        idle = {id(s) for s in everything(self.body) if s.k == 'do' and any(n.k == 'cell' and len(n.v.var.accesses) > 2 for x in s.a[0].a[1:] for n in nodes(x))} & self.idle()
        if idle:
            def drop(statements):
                for s in statements:
                    if lists(s): s.v = tuple(drop(x) for x in s.v) if isinstance(s.v, tuple) else drop(s.v)
                return [s for s in statements if id(s) not in idle]
            self.body = drop(self.body)
            return True
        rows = []
        for s in everything(self.body):
            for x in s.a:
                for n in nodes(x):
                    if n.k != 'call' or not n.v.shared: continue
                    try: sig, args = self.target(n)
                    except Failure: continue
                    if id(n) not in self.fresh and any(y.k == 'cell' and len(y.v.var.accesses) > 2 for z in n.a[len(args):] for y in nodes(z)): rows.append((n, sig, args))
        for n, sig, args in rows:
            n.v, n.a = self.single(n, sig), list(args)
        return bool(rows)

    def single(self, n, sig):
        """The function of a call when it stands for this one method."""
        f = Function(n.v.name if not n.v.shared else '%s__%s' % (self.names.type(sig.owner), sig.name), n.v.returns, n.v.params, [(sig.index, sig.cls, sig.own)])
        f.empty = n.v.empty
        return f

    def widen(self):
        """The method that is called tells how large a local is whose address it receives."""
        changed = False
        for s in everything(self.body):
            for y in s.a:
                for n in nodes(y):
                    if n.k != 'call' or not any(bare(x).k == 'ref' and bare(x).a[0].k == 'cell' and (n.v.shared or bare(x).a[0].v.agg is None) for x in n.a): continue
                    try: sig, args = self.target(n)
                    except Failure: continue
                    wants = ([('ptr', sig.owner)] if self.w.is_value(sig.owner) and not sig.static else [None] if not sig.static else []) + [p[0] if p[1] else ('ptr', p[0]) if self.w.is_value(p[0]) else None for p in sig.params]
                    for x, t in zip(args, wants):
                        x = bare(x)
                        if not t or t[0] != 'ptr' or x.k != 'ref' or x.a[0].k != 'cell' or t[1][0] != 'def' or not self.w.layout(t[1]): continue
                        size = self.w.size(t[1])
                        if x.a[0].v.size < size and size not in (1, 2, 4, 8):
                            x.a[0].v.size, x.a[0].v.agg, x.a[0].v.c = size, t[1], self.w.native.ctype(t[1]).lstrip('=')
                            x.a[0].c = x.a[0].v.c
                            changed = True
        return changed

    def picked(self):
        """An address or offset chosen by branches, from which one thing is read afterwards, becomes a choice of that thing."""
        defs, uses = {}, {}
        for s in everything(self.body):
            if s.k == 'set' and s.a[0].k == 'cell' and s.a[0].v.size == 8: defs.setdefault(s.a[0].v.var, []).append(s)
            for i, x in enumerate(s.a):
                for n in nodes(x):
                    if n.k == 'load':
                        for k, y in enumerate(n.a):
                            y = strip_numbers(y)
                            if y.k == 'cell' and y.v.use and (s.k != 'set' or i or n is not x): uses.setdefault(y.v.var, []).append((n, k))
        total = {}
        for s in everything(self.body):
            for i, x in enumerate(s.a):
                for n in nodes(x):
                    if n.k == 'cell' and n.v.use and not (s.k == 'set' and not i and n is x): total[n.v.var] = total.get(n.v.var, 0) + 1
        def address(x): return bare(x).k in ('statics', 'addr') and (bare(x).k == 'statics' or bare(x).a[0].k == 'load')
        for v, rows in defs.items():
            hits = uses.get(v, ())
            if v.param or len(rows) < 2 or not hits or len(hits) != total.get(v): continue
            n, k = hits[0]
            if any(j != k or m.v != n.v or len(m.a) != len(n.a) or not all(same(p, q) for p, q in zip(m.a, n.a)) for m, j in hits[1:]): continue
            if not k and len(n.a) == 1 and all(address(s.a[1]) for s in rows): made = lambda x: N('load', [clone(x)], n.v, n.c) if x.k == 'statics' else N('load', [clone(y) for y in x.a[0].a], (x.a[0].v[0] + n.v[0], x.a[0].v[1], n.v[2]), n.c)
            elif k == 1 and len(n.a) == 2 and all(bare(s.a[1]).k == 'num' for s in rows) and self.fixed(n.a[0]) and (self.typ(bare(n.a[0])) or ('ptr',))[0] not in ('array', 'ptr', 'marray'): made = lambda x: N('load', [clone(n.a[0])], (n.v[0] + n.v[1][0] * int(x.v), (), n.v[2]), n.c)
            else: continue
            size, c, name = n.v[2], n.c, self.normal.temp(n.c)
            for s in rows:
                x = made(bare(s.a[1]))
                roots = {y.v.var for y in nodes(x) if y.k == 'cell'}
                home = next(b for b in self.blocks() if any(y is s for y in b))
                at = i = next(i for i, y in enumerate(home) if y is s)
                for j in range(i + 1, len(home)):  # reading happens later than taking the address
                    y = home[j]
                    if y.k in LEAVE + ('label', 'case', 'default') or any(z.k in LEAVE or any(z is r for r in rows) or z.k == 'set' and z.a[0].k == 'cell' and z.a[0].v.var in roots for z in everything([y])) or any(q is m for z in everything([y]) for w in z.a for q in nodes(w) for m, _ in hits): break
                    at = j
                home[at + 1:at + 1] = [N('set', [self.normal.cell(name, size, c, None, True), x], None, c)]
                del home[i]
            for m, _ in hits: m.k, m.a, m.v = 'cell', [], Access(name, 0, size, None, True, False, c)
            return True
        return False

    def blocks(self):
        """Every list of statements."""
        todo = [self.body]
        while todo:
            b = todo.pop()
            yield b
            for s in b: todo += lists(s)

    def fixed(self, n):
        """Does this read the same everywhere? Parameters and static places nobody writes to."""
        for x in nodes(n):
            if x.k == 'cell' and any(s.k == 'set' and s.a[0].k == 'cell' and s.a[0].v.var is x.v.var for s in everything(self.body)) and sum(s.k == 'set' and s.a[0].k == 'cell' and s.a[0].v.var is x.v.var for s in everything(self.body)) + bool(x.v.var.param) > 1: return False
            if x.k == 'load' and any(s.k == 'set' and s.a[0].k == 'load' and s.a[0].v == x.v for s in everything(self.body)): return False
        return True

    # ---- one of two fields ----------------------------------------------------------------------
    def either(self):
        """A field picked by adding a yes/no value to an address is a choice between two fields."""
        changed = False

        def flag(x):
            x = strip_numbers(x)
            return x if self.typ(x) == BOOL else None

        def change(n):
            nonlocal changed
            n.a = [change(x) for x in n.a]
            if n.k != 'load' or len(n.a) != 2: return n
            t = self.typ(bare(n.a[0]))
            if not t or t[0] in ('array', 'ptr', 'marray') or t == STRING: return n
            x, (off, (scale,), size) = strip_numbers(n.a[1]), n.v
            base, sign, b = 0, 1, flag(x)
            if b is None and x.k == 'bin' and x.v in '+-':
                for p, q, s in ((x.a[0], x.a[1], 1 if x.v == '+' else -1), (x.a[1], x.a[0], 1)):
                    if strip_numbers(p).k == 'num' and flag(q) is not None and (x.v == '+' or p is x.a[0]): base, sign, b = strip_numbers(p).v, s, flag(q); break
            if b is None: return n
            changed = True
            return N('cond', [b] + [N('load', [clone(n.a[0])], (off + scale * (base + k), (), size), n.c) for k in (sign, 0)], None, n.c)
        for s in everything(self.body): s.a = [change(x) for x in s.a]
        return changed

    # ---- things copied as two halves ------------------------------------------------------------
    def half(self, n):
        """(whole 8 byte thing, 0 or 4) for one half of a field or value that cannot be cut."""
        if n.k == 'cast' and self.w.csize(n.c) == 4:
            x = strip_numbers(n)
            if x.k in ('cell', 'load') and (x.v.size if x.k == 'cell' else x.v[2]) == 8: n = N('sub', [x], (0, 4), n.c)
            elif x.k in ('cell', 'load', 'sub'): n = x
            elif x.k == 'bin' and x.v == '>>' and x.a[1].k == 'num' and x.a[1].v == 32 and x.a[0].c and self.w.csize(x.a[0].c) == 8: n = N('sub', [x.a[0]], (4, 4), n.c)
        if n.k == 'sub' and n.v[1] == 4 and n.v[0] in (0, 4) and bare(n.a[0]).k in ('cell', 'load') and self.w.csize(bare(n.a[0]).c) == 8:
            x = bare(n.a[0])
            if x.k == 'cell' and x.v.size != 8 or x.k == 'load' and x.v[2] != 8: return None
            rows = self.covered(x)
            number = x.k == 'cell' and x.v.var.size == 8 and x.v.var.lo == x.v.lo and (x.c == 'double' or x.v.var.type in (('prim', 10), ('prim', 11), ('prim', 13)))
            return (x, n.v[0]) if number or x.k == 'cell' and x.v.store.startswith('%h') or rows and len(rows) == 1 and rows[0][:2] == (0, 8) else None
        if n.k not in ('cell', 'load') or (n.v.size if n.k == 'cell' else n.v[2]) != 4: return None
        if n.k == 'cell' and n.v.store.startswith('%h'): at = n.v.lo
        else:
            rows = self.covered(n)
            if not rows or len(rows) != 1 or rows[0][1] != 8 or rows[0][0] not in (0, -4): return None
            at = -rows[0][0]
        if n.k == 'cell':
            v = Access(n.v.store, n.v.lo - at, 8, None, n.v.use, n.v.define, 'undefined8')
            v.var = n.v.var
            return N('cell', [], v, 'undefined8'), at
        return N('load', n.a, (n.v[0] - at, n.v[1], 8), 'undefined8'), at

    def whole(self, x):
        """Is this a reference, which nobody reads in halves?"""
        rows = self.covered(x) if x.k == 'load' or x.v.var is not None else None
        return bool(rows) and len(rows) == 1 and rows[0][:2] == (0, 8) and self.w.is_reference(self.typ(x))

    def halved(self):
        """Joins the two halves of one thing that travelled through two registers."""
        changed, partner, sets = False, {}, {}

        def plain(s):
            return s.a[0].v.var if s.a[0].k == 'cell' and s.a[0].v.size == 4 == s.a[0].v.var.size and not s.a[0].v.var.param else None

        def sweep(statements):
            nonlocal changed
            for s in statements:
                for x in lists(s): sweep(x)
                if s.k == 'set' and plain(s) is not None: sets.setdefault(plain(s), []).append(s)
            i = 0
            while i < len(statements):
                s = statements[i]
                a = self.half(s.a[1]) if s.k == 'set' else None
                t = self.half(s.a[0]) if a else None
                i += 1
                if not a: continue
                for j in range(i, min(i + 16, len(statements))):
                    o = statements[j]
                    if o.k != 'set' or effects(o.a[1]): break
                    b = self.half(o.a[1])
                    if b and b[1] != a[1] and same(a[0], b[0]):
                        u = self.half(o.a[0])
                        if t and u and t[1] == a[1] and u[1] == b[1] and same(t[0], u[0]):
                            s.a, s.c = [t[0], a[0]], 'undefined8'
                            del statements[j]
                            changed = True
                        elif s.a[0].k == 'cell' == o.a[0].k and a[1] == 0 and s.a[0].v.store == o.a[0].v.store == '<frame>' and o.a[0].v.lo == s.a[0].v.lo + 4 and self.whole(a[0]):
                            v = s.a[0].v
                            s.a, s.c = [N('cell', [], Access(v.store, v.lo, 8, None, False, True, 'undefined8'), 'undefined8'), a[0]], 'undefined8'
                            del statements[j]
                            changed = True
                        elif not t and not u and plain(s) is not None and plain(o) is not None and plain(s) is not plain(o): partner[id(s)], partner[id(o)] = (o, a[1], a[0]), (s, b[1], a[0])
                        break
                    if any(n.k == 'cell' and o.a[0].k == 'cell' and n.v.var is o.a[0].v.var for x in s.a for n in nodes(x)) or o.a[0].k != 'cell' and any(n.k == 'load' for n in nodes(s.a[1])) and not self.half(o.a[0]): break
        sweep(self.body)
        if changed: return True
        merged = {}
        def zero(s): return strip_numbers(s.a[1]).k == 'null' or strip_numbers(s.a[1]).k == 'num' and not strip_numbers(s.a[1]).v
        for v, rows in sets.items():  # both halves may also be cleared
            friends = {plain(partner[id(s)][0]) for s in rows if id(s) in partner}
            if len(friends) != 1: continue
            u = friends.pop()
            mine, theirs = [s for s in rows if id(s) not in partner and zero(s)], [s for s in sets.get(u, ()) if id(s) not in partner and zero(s)]
            if not mine or len(mine) != len(theirs): continue
            at, other = next((partner[id(s)][1], partner[id(s)][0]) for s in rows if id(s) in partner)
            for s in mine:
                for b in [self.body, *(x for y in everything(self.body) for x in lists(y))]:
                    i = next((i for i, x in enumerate(b) if x is s), None)
                    if i is None: continue
                    j = next((j for j, x in enumerate(b) if any(x is y for y in theirs)), None)
                    if j is None or id(b[j]) in partner: break
                    between = b[min(i, j) + 1:max(i, j)]
                    if any(n.k == 'cell' and n.v.var in (u, v) for y in everything(between) for x in y.a for n in nodes(x)) or any(y.k in LEAVE + ('label', 'case', 'default') for y in everything(between)): break
                    partner[id(s)], partner[id(b[j])] = (b[j], at, N('num', [], 0, 'undefined8')), (s, 4 - at, N('num', [], 0, 'undefined8'))
                    break
        for v, rows in sets.items():
            if v in merged or not all(id(s) in partner for s in rows): continue
            others = {plain(partner[id(s)][0]) for s in rows}
            if len(others) != 1 or len({partner[id(s)][1] for s in rows}) != 1: continue
            u = others.pop()
            if u in merged or len(sets[u]) != len(rows) or not all(id(s) in partner and plain(partner[id(s)][0]) is v for s in sets[u]): continue
            name = '%%h%d' % self.halves_made
            self.halves_made += 1
            merged[v], merged[u] = (name, partner[id(rows[0])][1]), (name, partner[id(sets[u][0])][1])
        if merged:
            gone = set()
            for s in list(everything(self.body)):
                if s.k == 'set' and plain(s) in merged:
                    name, at = merged[plain(s)]
                    if at: gone.add(id(s)); continue
                    s.a, s.c = [self.normal.cell(name, 8, 'undefined8', None, True), clone(partner[id(s)][2])], 'undefined8'
                    s.a[1] = partner[id(s)][2]

            def drop(statements):
                for s in statements:
                    if lists(s): s.v = tuple(drop(x) for x in s.v) if isinstance(s.v, tuple) else drop(s.v)
                return [s for s in statements if id(s) not in gone]
            self.body = drop(self.body)

            def change(n):
                if n.k == 'cell' and n.v.var in merged and n.v.use:
                    name, at = merged[n.v.var]
                    return N('cell', [], Access(name, at, 4, None, True, False, n.c), n.c)
                n.a = [change(x) for x in n.a]
                return n
            for s in everything(self.body): s.a = [change(x) for x in s.a]
            return True

        def join(n):
            nonlocal changed
            n.a = [join(x) for x in n.a]
            if n.k == 'concat' and n.v == (4, 4):
                a, b = self.half(n.a[0]), self.half(n.a[1])
                if a and b and a[1] == 4 and b[1] == 0 and same(a[0], b[0]): changed = True; return a[0]
            return n
        for s in everything(self.body): s.a = [join(x) for x in s.a]
        return changed

    # ---- pointers to locals ---------------------------------------------------------------------
    def local_pointers(self):
        defs, held = {}, {}
        for s in everything(self.body):
            if s.k == 'set' and s.a[0].k == 'cell': defs.setdefault(s.a[0].v.var, []).append(s)
        used, taken, mixed = set(), {}, set()
        for s in everything(self.body):
            for x in s.a:
                under = set()
                for n in nodes(x):
                    if n.k in ('ref', 'addr') and n.a[0].k == 'cell': taken.setdefault(n.a[0].v.store, set()).add(n.a[0].v.lo); under.add(id(n.a[0]))
                    if n.k == 'cell' and n.v.use and id(n) not in under: used.add(n.v.var)
        for v, rows in defs.items():
            if v.param or v.size != 8: continue
            if all(bare(s.a[1]).k == 'statics' and bare(s.a[1]).v == bare(rows[0].a[1]).v for s in rows): held[v] = rows[:1]; continue
            points = [s for s in rows if bare(s.a[1]).k in ('addr', 'ref') and bare(s.a[1]).a[0].k == 'cell']
            if len(points) != len(rows):  # the others may already be the thing itself
                if not points or not all(s in points or s.a[1].k == 'cell' and s.a[1].v.size != 8 and s.v != 'ref' for s in rows): continue
                mixed.add(v)
                rows = points
            if any(a.define and a.size != 8 for a in v.accesses): continue
            if v not in used and any(lo <= v.lo < lo + 0x100 for lo in taken.get(v.store, ())): continue  # may still be read through a pointer
            held[v] = rows
        if not held: return False
        if self.wider(held): return True
        idle = self.unread(held)
        if idle:
            def drop(statements):
                for s in statements:
                    if lists(s): s.v = tuple(drop(x) for x in s.v) if isinstance(s.v, tuple) else drop(s.v)
                return [s for s in statements if id(s) not in idle]
            self.body = drop(self.body)
            return True

        def change(n, inside=None):
            if n.k == 'cell' and n.v.var in fixed and n.v.use: return N('statics', [], fixed[n.v.var], n.c)
            if n.k == 'load' and bare(n.a[0]).k == 'cell' and bare(n.a[0]).v.var in single:
                x, (off, scales, size) = single[bare(n.a[0]).v.var], n.v
                if scales: raise Failure('index into a local')
                return N('cell', [], Access(x.v.store, x.v.lo + off, size, self.w.types[n.c] if self.w.is_struct(n.c) else None, inside != 'target', inside in ('target', 'ref'), n.c), n.c)
            if n.k == 'cell' and n.v.var in single and n.v.use:
                x = clone(single[n.v.var])
                x.v.use = x.v.define = True
                return N('ref', [x], None, x.c + '*')
            n.a = [change(x, 'ref' if n.k in ('ref', 'addr') else None) for x in n.a]
            return n
        fixed = {v: bare(rows[0].a[1]).v for v, rows in held.items() if bare(rows[0].a[1]).k == 'statics'}
        single = {v: bare(rows[0].a[1]).a[0] for v, rows in held.items() if len(rows) == 1 and v not in fixed and v not in mixed}
        if single or fixed:
            def sweep(statements):
                out = []
                for s in statements:
                    if s.k == 'set' and s.a[0].k == 'cell' and (s.a[0].v.var in single or s.a[0].v.var in fixed): continue
                    s.a = [change(x, 'target' if s.k == 'set' and i == 0 else None) for i, x in enumerate(s.a)]
                    if s.k == 'if': s.v = tuple(sweep(x) for x in s.v)
                    elif s.k in ('while', 'dowhile', 'switch', 'block'): s.v = sweep(s.v)
                    elif s.k in ('for', 'try'): s.v = tuple(sweep(x) for x in s.v)
                    out.append(s)
                return out
            self.body = sweep(self.body)
            return True
        moving = {id(s): v for v, rows in held.items() for s in rows}  # either of several locals: only its value matters, taken once the local is filled

        def sink(statements):
            for s in statements:
                if lists(s): s.v = tuple(sink(x) for x in s.v) if isinstance(s.v, tuple) else sink(s.v)
            for i in range(len(statements) - 1, -1, -1):
                s = statements[i]
                if id(s) not in moving: continue
                v, j = moving[id(s)], i + 1
                while j < len(statements):
                    t = list(everything([statements[j]]))
                    if any(x.k in ('goto', 'break', 'continue', 'return', 'label', 'case', 'default', 'fault', 'throw', 'rethrow', 'badcast') for x in t) or any(n.k == 'cell' and n.v.var is v for x in t for y in x.a for n in nodes(y)): break
                    j += 1
                statements.insert(j, s)
                del statements[i]
            return statements
        self.body = sink(self.body)
        copies = []
        for v, rows in held.items():
            for s in rows:
                x = clone(bare(s.a[1]).a[0])
                x.v.use, x.v.define = True, False
                s.a[1], s.v = x, 'ref'
                copies.append((s.a[0].v, x.v))
        self.flow = Flow(self.body, self.size, self.w.holes)
        for to, source in copies: self.unchanged(to, source)
        return True

    def wider(self, held):
        """What is read through a pointer tells how large the local behind it is."""
        reach, changed = {}, False
        for s in everything(self.body):
            for x in s.a:
                for n in nodes(x):
                    if n.k == 'load' and bare(n.a[0]).k == 'cell' and bare(n.a[0]).v.var in held and not n.v[1]:
                        v = bare(n.a[0]).v.var
                        if n.v[0] + n.v[2] > reach.get(v, (0,))[0]: reach[v] = (n.v[0] + n.v[2], n)
                    if n.k == 'call' and not n.v.shared:
                        for y, c in zip(n.a, n.v.params):
                            y, c = bare(y), (c or '')[:-1]
                            if y.k == 'cell' and y.v.var in held and self.w.is_struct(c) and self.w.csize(c) > reach.get(y.v.var, (0,))[0]: reach[y.v.var] = (self.w.csize(c), N('load', [y], (0, (), self.w.csize(c)), c))
        for v, (size, n) in reach.items():
            if len(held[v]) < 2: continue
            for s in held[v]:
                x = bare(s.a[1]).a[0]
                if x.k == 'cell' and (x.v.size < size or x.v.size > size and n.v[0] == 0 and self.w.is_struct(n.c) and self.w.csize(n.c) == size):
                    x.v.size, x.v.agg, changed = size, self.w.types[n.c] if n.v[0] == 0 and self.w.is_struct(n.c) else None, True
                    x.c = n.c if n.v[0] == 0 else 'undefined1[%d]' % size
        return changed

    def unread(self, held):
        """Statements that only fill a buffer, picked by a pointer, that nobody reads afterwards."""
        stores, other = {}, set()
        for s in everything(self.body):
            for i, x in enumerate(s.a):
                for n in nodes(x):
                    if n.k != 'cell' or n.v.var not in held or not n.v.use: continue
                    if s.k == 'set' and i == 0 and x.k == 'load' and len(x.a) == 1 and x.v[0] == 0 and bare(x.a[0]) is n and not effects(s.a[1]): stores.setdefault(n.v.var, []).append(s)
                    else: other.add(n.v.var)
        out = set()
        for v, rows in held.items():
            if len(rows) < 2 or v in other or v not in stores: continue
            size = max(s.a[0].v[2] for s in stores[v])
            own = [bare(s.a[1]).a[0].v for s in rows]
            real = {s.a[0].v.var for s in everything(self.body) if s.k == 'set' and s.a[0].k == 'cell' and bare(s.a[1]).k in ('ref', 'addr')} - {v}
            own += [a for a, p in self.flow.through.values() if p.var not in real]  # uses of this pointer, or of something else kept in its place
            if any(self.read_later(s.a[0].v, x, size, own) for s, x in zip(rows, own)): continue
            out |= {id(s) for s in rows + stores[v]}
        return out

    def read_later(self, pointer, local, size, own):
        home = next((b, i + 1) for b in self.flow.blocks for i, (a, k) in enumerate(b.events) if a is pointer and k == 'd')
        todo, seen = [home], set()
        while todo:
            b, i = todo.pop()
            if i == 0:
                if b in seen: continue
                seen.add(b)
            for a, k in b.events[i:]:
                if a.store != local.store or a.lo >= local.lo + size or local.lo >= a.lo + a.size or any(a is x for x in own): continue
                if k == 'u': return True
                if a.lo <= local.lo and a.lo + a.size >= local.lo + size: break
            else: todo += [(t, 0) for t in b.to]
        return False

    def unchanged(self, to, source):
        """A copy may only stand for a pointer if the original does not change before the last use."""
        home = next((b, i + 1) for b in self.flow.blocks for i, (a, k) in enumerate(b.events) if a is to and k == 'd')
        todo, seen = [(*home, False)], set()
        while todo:
            b, i, dirty = todo.pop()
            if i == 0:
                if (b, dirty) in seen: continue
                seen.add((b, dirty))
            for a, k in b.events[i:]:
                if a.store == to.store and a.lo < to.lo + to.size and to.lo < a.lo + a.size:
                    if k == 'd': break
                    if dirty: raise Failure('local that changes while a pointer to it is in use')
                elif k == 'd' and a.store == source.store and a.lo < source.lo + source.size and source.lo < a.lo + a.size: dirty = True
            else: todo += [(t, 0, dirty) for t in b.to]

    # ---- copies of several fields at once -------------------------------------------------------
    def pieces(self, t, at, size):
        """Offsets where fields begin inside [at, at + size) of a value type."""
        out = set()
        for o, s, _, _ in self.w.leaves(t):
            if at < o < at + size: out.add(o - at)
            if at < o + s < at + size: out.add(o + s - at)
        return out

    def cuts(self, n):
        """Where a value has to be cut so that each part is one thing. None: it cannot be cut."""
        if n.k == 'cast' and self.w.csize(n.c) == 8 and n.a[0].k in ('cell', 'load', 'concat'): return self.cuts(n.a[0])
        if n.k == 'concat': return {n.v[1]}
        if n.k == 'bin' and n.v == '<<' and self.w.csize(n.c) == 8 and n.a[1].k == 'num' and n.a[1].v in (8, 16, 32): return {n.a[1].v // 8}
        if n.k == 'bin' and n.v in '&|^' and self.w.csize(n.c) == 8: return set().union(*(self.cuts(x) for x in n.a if x.k != 'num'))
        if n.k == 'cell':
            v, lo, size = n.v.var, n.v.lo - n.v.var.lo, n.v.size
            if v.type and self.w.is_value(v.type) and self.w.layout(v.type):
                if lo == 0 and size == v.size: return set()
                hit = self.w.descend(v.type, lo, size)
                return self.edges(n, size) if hit is None or hit[1] is None else set()
            return {c - n.v.lo for c in v.cuts if n.v.lo < c < n.v.lo + size}
        if n.k == 'load':
            try: root, steps, t = self.place(n)
            except Failure: t = 0
            if t is not None and t != 0: return set()
            off, scales, size = n.v
            return self.edges(n, size)
        return set()

    def solid(self, n):
        """Offsets inside the small fields of a known struct: nothing is cut there because of what else lies in the same place at other times."""
        t = n.v.var.type if n.k == 'cell' else None
        if not t or t[0] != 'def' or not self.w.is_value(t) or not self.w.layout(t): return set()
        at = n.v.lo - n.v.var.lo
        return {i - at for o, s, _, _ in self.w.leaves(t) if s <= 4 for i in range(o + 1, o + s)}

    def edges(self, n, size):
        """Where plain fields begin and end inside a place."""
        rows = self.covered(n)
        if rows is None: return self.span(n) if n.k == 'load' and size > 4 else set()
        return {p for o, s, _ in rows for p in (o, o + s) if 0 < p < size}

    def span(self, n):
        """Cuts found by probing each four bytes."""
        off, scales, size = n.v
        out = set()
        for at in range(4, size, 4): out.add(at)
        good = set()
        for at in sorted(out):
            probe = N('load', n.a, (off + at, scales, 4), 'undefined4')
            try: self._place(probe); good.add(at); continue
            except Failure: pass
            for s in (8, 1, 2):
                try: self._place(N('load', n.a, (off + at, scales, s), RAWC[s])); good.add(at); break
                except Failure: pass
        return good

    def part(self, n, lo, size):
        c = RAWC.get(size, 'undefined1[%d]' % size)
        if lo == 0 and n.k in ('bin', 'un', 'math', 'conv', 'call', 'cond') and n.c and self.w.csize(n.c) == size and not (n.k == 'bin' and n.v in '&|^' and size == 8): return n
        if n.k == 'cell':
            v = n.v
            return N('cell', [], Access(v.store, v.lo + lo, size, None, v.use, v.define, c), c)
        if n.k == 'load': return N('load', [clone(x) for x in n.a], (n.v[0] + lo, n.v[1], size), c)
        if n.k == 'zero': return N('zero', [], size, c) if size > 8 else N('num', [], 0, c)
        if n.k == 'num': return N('num', [], (int(n.v) >> 8 * lo) & ((1 << 8 * size) - 1), c)
        if n.k == 'null': return N('null', [], None, c)
        if n.k == 'cast':
            full = self.w.csize(n.a[0].c) if n.a[0].c else 8
            if lo >= full and lo + size <= 8 and n.c.startswith('u'): return N('num', [], 0, c)
            if lo + size > full: raise Failure('part of a widened number')
            return self.part(n.a[0], lo, size)
        if n.k == 'concat':
            high, low = n.v
            if lo == low and size == high: return n.a[0]
            if lo == 0 and size == low: return n.a[1]
            return self.part(n.a[0], lo - low, size) if lo >= low else self.part(n.a[1], lo, size)
        if n.k == 'sub': return self.part(n.a[0], lo + n.v[0], size)
        if n.k == 'bin' and n.v == '<<' and n.a[1].k == 'num' and n.a[1].v % 8 == 0:
            by = n.a[1].v // 8
            if lo + size <= by: return N('num', [], 0, c)
            if lo >= by: return self.part(n.a[0], lo - by, size)
        if n.k == 'bin' and n.v == '>>' and n.a[1].k == 'num' and n.a[1].v % 8 == 0 and n.a[0].c not in ('longlong', 'int', 'short', 'sbyte'):
            by, full = n.a[1].v // 8, self.w.csize(n.a[0].c)
            if lo + by >= full: return N('num', [], 0, c)
            if lo + by + size <= full: return self.part(n.a[0], lo + by, size)
        if n.k == 'bin' and n.v in '&|^': return self.bits(n.v, *(self.part(x, lo, size) for x in n.a), c)
        raise Failure('part of %s' % n.k)

    def narrow(self, n):
        """The low or high half of a pair of values is a read of just that half."""
        n.a = [self.narrow(x) for x in n.a]
        lo = None
        if n.k == 'bin' and self.w.csize(n.c) == 4:  # (color >> 8) & 255 is color.g
            x = n
            mask = x.v == '&' and x.a[1].k == 'num' and x.a[1].v == 255
            if mask: x = x.a[0]
            while x.k == 'cast' and self.w.csize(x.c) == 4: x = x.a[0]
            if x.k == 'bin' and x.v in ('>>', '>>>') and x.a[1].k == 'num' and x.a[1].v in ((8, 16, 24) if mask else (24,)):
                y = x.a[0]
                while y.k == 'cast' and self.w.csize(y.c) == 4: y = y.a[0]
                t = y.v.var.type if y.k == 'cell' and y.v.size == 4 and y.v.var is not None else None
                if t and t[0] == 'def' and self.w.is_value(t) and any(r[0] == x.a[1].v // 8 and self.w.size(r[2]) == 1 for r in self.w.layout(t)):
                    self.narrowed = True
                    return N('cast', [self.part(y, x.a[1].v // 8, 1)], None, n.c)
        if n.k == 'cast' and 0 < self.w.csize(n.c) < 8 and not n.c.endswith('*'): x, lo, size = n.a[0], 0, self.w.csize(n.c)
        elif n.k == 'sub': x, (lo, size) = n.a[0], n.v
        if lo is None: return n
        while x.k == 'cast' and self.w.csize(x.c) == 8: x = x.a[0]
        if x.k == 'bin' and x.v == '>>' and x.a[1].k == 'num' and x.a[1].v % 8 == 0 and x.a[0].c not in ('longlong', 'int'): lo, x = lo + x.a[1].v // 8, x.a[0]
        while x.k == 'cast' and self.w.csize(x.c) == 8: x = x.a[0]
        if x.k == 'typed' and x.a[0].k == 'num': x = x.a[0]
        if x.k == 'num' and lo and not isinstance(x.v, float):
            self.narrowed = True
            return N('num', [], int(x.v) >> 8 * lo & (1 << 8 * size) - 1, n.c)
        if x.k == 'cell' and x.v.var is None: return n  # was just cut, comes again
        if x.k == 'cell' and x.v.size > size:
            v = x.v.var
            at = x.v.lo + lo
            t = v.type
            struct = t and self.w.is_value(t) and self.w.layout(t)
            if at + size in v.cuts or at in v.cuts or struct: pass
            else: return n
        elif x.k == 'concat' and x.v[1] == size and lo in (0, size): pass
        elif x.k == 'bin' and x.v in ('&', '|', '^') and size == 4 and lo in (0, 4) and self.w.csize(x.c) == 8 and any(self.halves(y) for y in x.a): pass
        elif x.k == 'load' and x.v[2] > size and self.place_type(x) is None: pass
        else: return n
        self.narrowed = True
        r = self.part(x, lo, size)
        if n.k == 'cast' and not n.c.startswith('undefined') and self.w.tree(n.c) != FLOAT: r = N('cast', [r], None, n.c)
        return r

    def halves(self, x):
        """Is this an 8 byte value put together from two parts?"""
        while x.k == 'cast' and self.w.csize(x.c) == 8: x = x.a[0]
        if x.k == 'bin' and x.v in ('&', '|', '^'): return any(self.halves(y) for y in x.a)
        return x.k == 'concat' and x.v == (4, 4) or x.k == 'cell' and x.v.size == 8 and x.v.lo + 4 in x.v.var.cuts

    def place_type(self, n):
        try: return self.place(n)[2]
        except Failure: return None

    def bits(self, op, a, b, c):
        """Bit operations on halves of a pair, which usually change signs."""
        for x, y in ((a, b), (b, a)):
            if y.k == 'num':
                full = (1 << 8 * self.w.csize(c)) - 1
                if int(y.v) == 0: return N('num', [], 0, c) if op == '&' else x
                if int(y.v) == full and op == '&': return x
        return N('bin', [a, b], op, c)

    def split(self):
        self.narrowed = False
        for s in everything(self.body): s.a = [self.narrow(x) for x in s.a]
        if self.narrowed: return True
        changed = False

        def sweep(statements):
            nonlocal changed
            out = []
            for s in statements:
                if s.k == 'if': s.v = tuple(sweep(x) for x in s.v)
                elif s.k in ('while', 'dowhile', 'switch', 'block'): s.v = sweep(s.v)
                elif s.k in ('for', 'try'): s.v = tuple(sweep(x) for x in s.v)
                if s.k == 'set' and s.v != 'ref':
                    target, value = s.a
                    size = target.v.size if target.k == 'cell' else target.v[2] if target.k == 'load' else 0
                    x = value
                    if value.k == 'cell' and value.v.size > size and target.k == 'cell': out.append(s); continue  # a pointer that stands for the whole thing
                    while x.k == 'cast' and x.a[0].c and self.w.csize(x.c) == self.w.csize(x.a[0].c) == size: x = x.a[0]
                    if x is not value and x.k == 'cell' and x.v.var.cuts: s.a[1] = value = x  # storing keeps the bits, whatever they are called
                    if not effects(value) and (self.blank(target) and not self.covered(value) or self.blank(value) and not self.covered(target)): changed = True; continue  # only padding
                    points = self.cuts(target) | self.cuts(value) if size > 1 else set()
                    points = sorted(p for p in points - (self.solid(target) | self.solid(value) if size > 8 or value.k in ('cell', 'load') else set()) if 0 < p < size)
                    if points and size == 8 and (target.k in ('cell', 'load') and self.whole(target) or value.k in ('cell', 'load') and self.whole(value)): points = []
                    if points:
                        changed = True
                        if value.k not in ('cell', 'load', 'zero', 'num', 'null', 'cast', 'concat', 'sub') and not (value.k == 'bin' and (value.v in ('&', '|', '^', '<<') or value.v == '>>' and value.a[1].k == 'num' and value.a[1].v % 8 == 0 and value.a[0].c not in ('longlong', 'int', 'short', 'sbyte'))):
                            if target.k == 'cell' and target.v.store.startswith('%'): raise Failure('half of a computed value', repr(s)[:400])
                            t = self.typ(value)
                            c = self.w.native.ctype(t).lstrip('=') if t and t[0] not in ('class', 'statics') else RAWC.get(size)
                            name = self.normal.temp(c)
                            out.append(N('set', [self.normal.cell(name, size, c, t if t and self.w.is_struct(c) else None, True), value], None, c))
                            value = self.normal.cell(name, size, c)
                        edges = [0] + points + [size]
                        for a, b in zip(edges, edges[1:]): out.append(N('set', [self.part(target, a, b - a), clone(self.part(value, a, b - a))], None, RAWC.get(b - a, '')))
                        continue
                out.append(s)
            return out
        self.body = sweep(self.body)
        return changed
