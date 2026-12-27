"""Finds the real variables: puts side effects into statements of their own, then follows every byte of local storage from its writes to its reads."""
from .lower import Access, N, Unsupported

QUIET = ('num', 'null', 'text', 'class', 'method', 'typeref', 'code', 'zero', 'fieldref')
CALLS = ('call', 'icall', 'pcall', 'vcall', 'new', 'throw', 'rethrow', 'fault', 'badcast', 'exchange', 'castclass', 'event')
LEAVING = ('throw', 'rethrow', 'fault', 'badcast')
LISTS = {'if': (0, 1), 'switch': (0,), 'while': (0,), 'dowhile': (0,), 'for': (0, 1)}


def clone(n):
    v = n.v
    if n.k == 'cell':
        v = Access(v.store, v.lo, v.size, v.agg, v.use, v.define, v.c)
        v.var, v.guess, v.options = n.v.var, n.v.guess, n.v.options
    new = N(n.k, [clone(x) for x in n.a], v, n.c)
    if n.k == 'bin': new.was = n.was
    return new


def nodes(n):
    yield n
    for x in n.a: yield from nodes(x)


def lists(s):
    """The statement lists inside a statement."""
    if s.k == 'if': return list(s.v)
    if s.k in ('while', 'dowhile', 'switch', 'block', 'foreach'): return [s.v]
    if s.k in ('for', 'try'): return list(s.v)
    return []


def everything(statements):
    for s in statements:
        yield s
        for x in lists(s): yield from everything(x)


def effects(n): return n.k in CALLS or any(effects(x) for x in n.a)


def reads(n): return n.k in ('load', 'cell', 'statics') or any(reads(x) for x in n.a)


def lower_half(target, value):
    """'x = (upper half of x, y)' and 'x = x & 0xffffffff00000000' only write the lower half."""
    def plain(n):
        while n.k == 'cast': n = n.a[0]
        return n
    x = plain(value)
    if target.k == 'cell' and target.v.size == 8:
        def mine(n, lo, size): return n.k == 'cell' and n.v.store == target.v.store and n.v.lo == target.v.lo + lo and n.v.size == size
        new = None
        if x.k == 'concat' and x.v == (4, 4) and mine(plain(x.a[0]), 4, 4): new = x.a[1]
        elif x.k == 'bin' and x.v == '&' and mine(plain(x.a[0]), 0, 8) and plain(x.a[1]).k == 'num' and int(plain(x.a[1]).v) & 0xffffffffffffffff == 0xffffffff00000000: new = N('num', [], 0, 'undefined4')
        if new is not None: return N('cell', [], Access(target.v.store, target.v.lo, 4, None, False, True, new.c), new.c), new
    return target, value


def snapshot(statements):
    """A copy of statements that nothing else changes."""
    def copy(s):
        r = N(s.k, [clone(x) for x in s.a], s.v, s.c)
        r.was = s.was
        if lists(s): r.v = tuple([copy(x) for x in b] for b in s.v) if isinstance(s.v, tuple) else [copy(x) for x in s.v]
        return r
    return [copy(s) for s in statements]


class Normal:
    """Leaves no assignment inside an expression; what must run conditionally goes behind a flag."""
    def __init__(self): self.count = 0

    def temp(self, c, size=None):
        self.count += 1
        return '%%t%d' % self.count

    def cell(self, store, size, c, agg=None, define=False): return N('cell', [], Access(store, 0, size, agg, not define, define, c), c)

    def expression(self, n):
        """(statements to run first, value)"""
        k = n.k
        if k == 'setx':
            target, value = n.a
            pre, value = self.expression(value)
            for i, x in enumerate(target.a):
                p, target.a[i] = self.expression(x)
                pre = p + pre
            back = clone(target)
            if back.k == 'cell': back.v.use, back.v.define = True, False
            if n.v == 'post':
                t = self.temp(n.c)
                size = target.v.size if target.k == 'cell' else target.v[2]
                return pre + [N('set', [self.cell(t, size, n.c, None, True), back], None, n.c), N('set', [target, value], None, n.c)], self.cell(t, size, n.c)
            return pre + [N('set', [target, value], None, n.c)], back
        if k == 'comma':
            pre = []
            for x in n.a[:-1]:
                p, x = self.expression(x)
                pre += p
                if effects(x): pre.append(N('do', [x]))
            p, x = self.expression(n.a[-1])
            return pre + p, x
        if k == 'bin' and n.v in ('&&', '||'):
            first, a = self.expression(n.a[0])
            later, b = self.expression(n.a[1])
            if not later: return first, N(k, [a, b], n.v, n.c)
            t = self.temp('bool')
            test = a if n.v == '&&' else N('un', [a], '!', 'bool')
            start = N('set', [self.cell(t, 1, 'bool', None, True), N('num', [], n.v == '||', 'bool')], None, 'bool')
            return first + [start, N('if', [test], (later + [N('set', [self.cell(t, 1, 'bool', None, True), b], None, 'bool')], []))], self.cell(t, 1, 'bool')
        if k == 'cond':
            first, c = self.expression(n.a[0])
            p, a = self.expression(n.a[1])
            q, b = self.expression(n.a[2])
            if not p and not q: return first, N(k, [c, a, b], n.v, n.c)
            t, size = self.temp(n.c), 8 if n.c.endswith('*') else {'bool': 1, 'float': 4, 'int': 4, 'uint': 4, 'undefined4': 4, 'byte': 1}.get(n.c, 8)
            return first + [N('if', [c], (p + [N('set', [self.cell(t, size, n.c, None, True), a], None, n.c)], q + [N('set', [self.cell(t, size, n.c, None, True), b], None, n.c)]))], self.cell(t, size, n.c)
        pre, out = [], []
        for x in n.a:
            p, y = self.expression(x)
            if p:
                for i, z in enumerate(out):  # evaluated earlier, so it must not see what p changes
                    if z.k in QUIET or z.k in ('ref', 'addr') or not reads(z) and not effects(z): continue
                    if z.k == 'cell' and not any(s.k == 'set' and s.a[0].k == 'cell' and s.a[0].v.store == z.v.store for s in everything(p)): continue
                    t = self.temp(z.c)
                    size = z.v.size if z.k == 'cell' else z.v[2] if z.k == 'load' else 8
                    pre.append(N('set', [self.cell(t, size, z.c, None, True), z], None, z.c))
                    out[i] = self.cell(t, size, z.c)
                pre += p
            out.append(y)
        n.a = out
        return pre, n

    def body(self, statements):
        out = []
        for s in statements: out += self.statement(s)
        return out

    def statement(self, s):
        k = s.k
        if k == 'set':
            target, value = s.a
            target, value = lower_half(target, value)
            pre, value = self.expression(value)
            if value.k in LEAVING: return pre + [value]
            if any(x.k in ('setx', 'comma') for x in nodes(target)):
                p, target = self.expression(target)
                pre = p + pre
            return pre + [N('set', [target, value], None, s.c)]
        if k in ('do', 'return', 'switch') and s.a:
            pre, x = self.expression(s.a[0])
            if k == 'do' and x.k in LEAVING: return pre + [x]
            if k == 'do' and not effects(x): return pre
            return pre + [N(k, [x], self.body(s.v) if k == 'switch' else s.v, s.c)]
        if k == 'if':
            pre, c = self.expression(s.a[0])
            return pre + [N('if', [c], (self.body(s.v[0]), self.body(s.v[1])))]
        if k == 'while':
            pre, c = self.expression(s.a[0])
            body = self.body(s.v)
            if not pre: return [N('while', [c], body)]
            return [N('while', [N('num', [], True, 'bool')], pre + [N('if', [c], ([], [N('break')]))] + body)]
        if k == 'dowhile':
            pre, c = self.expression(s.a[0])
            body = self.body(s.v)
            if pre and self.continues(body):
                self.count += 1
                label = 'again_%d' % self.count
                body = self.redirect(body, label) + [N('label', [], label)]
            return [N('dowhile', [c], body + pre)]
        if k == 'for':
            pre, c = self.expression(s.a[0])
            step, body = self.body(s.v[0]), self.body(s.v[1])
            if not pre and all(x.k in ('set', 'do') for x in step): return [N('for', [c], (step, body))]
            if self.continues(body):
                self.count += 1
                label = 'again_%d' % self.count
                body = self.redirect(body, label) + [N('label', [], label)]
            return [N('while', [N('num', [], True, 'bool')], pre + [N('if', [c], ([], [N('break')]))] + body + step)]
        if k == 'try': return [N('try', [], tuple(self.body(x) for x in s.v), s.c)]
        return [s]

    def continues(self, body):
        return any(s.k == 'continue' or s.k in ('if', 'switch', 'try') and any(self.continues(x) for x in lists(s)) for s in body)

    def redirect(self, body, label):
        out = []
        for s in body:
            if s.k == 'continue': s = N('goto', [], label)
            elif s.k in ('if', 'try'): s = N(s.k, s.a, tuple(self.redirect(x, label) for x in s.v), s.c)
            elif s.k == 'switch': s = N('switch', s.a, self.redirect(s.v, label))
            out.append(s)
        return out


class Block:
    __slots__ = ('events', 'to', 'at')

    def __init__(self): self.events, self.to, self.at = [], [], 0


class Var:
    """One variable of the original program (or one the optimizer made)."""
    def __init__(self, store, lo, size): self.store, self.lo, self.size, self.accesses, self.type, self.name, self.param, self.cuts = store, lo, size, [], None, None, None, ()

    def __repr__(self): return self.name or '%s@%d:%d' % (self.store, self.lo, self.size)


class Flow:
    def __init__(self, statements, params, holes=None):
        """params: {store: size}; holes(struct type): its bytes that belong to no field"""
        self.holes = holes
        self.blocks, self.labels, self.now, self.handlers = [], {}, None, []
        self.now = self.block()
        self.entry = {}
        for name, size in params.items():
            a = Access(name, 0, size, None, False, True, '')
            self.entry[name] = a
            self.now.events.append((a, 'd'))
        self.pointers, self.through = self.pointing(statements), {}
        self.run(statements, None, None)
        self.solve()

    def block(self):
        b = Block()
        self.blocks.append(b)
        return b

    def pointing(self, statements):
        """Locals that hold the address of this or that other local: using them uses those."""
        rows, count = {}, {}
        for s in everything(statements):
            if s.k != 'set' or s.a[0].k != 'cell' or s.a[0].v.size != 8: continue
            x, home = s.a[1], (s.a[0].v.store, s.a[0].v.lo)
            count[home] = count.get(home, 0) + 1
            while x.k == 'cast': x = x.a[0]
            if x.k in ('ref', 'addr') and x.a[0].k == 'cell': rows.setdefault(home, []).append(x.a[0].v)
        return {k: v for k, v in rows.items() if count[k] > 1}

    def go(self, *targets):
        for t in targets: self.now.to.append(t)

    # ---- order of evaluation --------------------------------------------------------------------
    def expression(self, n):
        if n.k == 'cell':
            if n.v.use: self.now.events.append((n.v, 'u'))
            if n.v.define: self.now.events.append((n.v, 'd'))
            for v in self.pointers.get((n.v.store, n.v.lo), ()) if n.v.use else ():
                through = Access(v.store, v.lo, v.size, None, True, True, '')
                self.through[id(through)] = through, n.v
                self.now.events += [(through, 'u'), (through, 'd')]
            return
        if n.k == 'bin' and n.v in ('&&', '||'):
            self.expression(n.a[0])
            right, end = self.block(), self.block()
            self.go(right, end)
            self.now = right
            self.expression(n.a[1])
            self.go(end)
            self.now = end
            return
        if n.k == 'cond':
            self.expression(n.a[0])
            a, b, end = self.block(), self.block(), self.block()
            self.go(a, b)
            for x, y in ((a, n.a[1]), (b, n.a[2])):
                self.now = x
                self.expression(y)
                self.go(end)
            self.now = end
            return
        late = []
        for x in n.a:
            if x.k == 'ref' and x.a[0].k == 'cell':
                v = x.a[0].v
                if v.use: self.now.events.append((v, 'u'))
                if v.define: late.append((v, 'd'))
            else: self.expression(x)
        self.now.events += late

    def target(self, n):
        for x in n.a: self.expression(x)
        if n.k == 'cell': self.now.events.append((n.v, 'd'))

    def label(self, name):
        if name not in self.labels: self.labels[name] = self.block()
        return self.labels[name]

    def run(self, statements, leave, again):
        for s in statements:
            k = s.k
            if self.handlers:  # every statement may end in the catch block
                b = self.block()
                self.go(b, self.handlers[-1])
                self.now = b
            if k == 'set': self.expression(s.a[1]); self.target(s.a[0])
            elif k in ('do', 'expr'): self.expression(s.a[0])
            elif k == 'if':
                self.expression(s.a[0])
                a, b, end = self.block(), self.block(), self.block()
                self.go(a, b)
                for x, y in ((a, s.v[0]), (b, s.v[1])):
                    self.now = x
                    self.run(y, leave, again)
                    self.go(end)
                self.now = end
            elif k in ('while', 'for'):
                top, body, end = self.block(), self.block(), self.block()
                step = self.block() if k == 'for' else top
                self.go(top)
                self.now = top
                self.expression(s.a[0])
                endless = s.a[0].k == 'num' and s.a[0].v
                self.go(*((body,) if endless else (body, end)))
                self.now = body
                self.run(s.v[1] if k == 'for' else s.v, end, step)
                self.go(step)
                if k == 'for':
                    self.now = step
                    self.run(s.v[0], None, None)
                    self.go(top)
                self.now = end
            elif k == 'dowhile':
                body, test, end = self.block(), self.block(), self.block()
                self.go(body)
                self.now = body
                self.run(s.v, end, test)
                self.go(test)
                self.now = test
                self.expression(s.a[0])
                self.go(*((body,) if s.a[0].k == 'num' and s.a[0].v else (body, end)))
                self.now = end
            elif k == 'switch':
                self.expression(s.a[0])
                end, head = self.block(), self.now
                self.now = self.block()
                default = False
                for x in s.v:
                    if x.k in ('case', 'default'):
                        b = self.block()
                        self.go(b)
                        head.to.append(b)
                        self.now = b
                        default |= x.k == 'default'
                    else: self.run([x], end, again)
                self.go(end)
                if not default: head.to.append(end)
                self.now = end
            elif k == 'try':
                handler, end = self.block(), self.block()
                self.handlers.append(handler)
                self.run(s.v[0], leave, again)
                self.handlers.pop()
                self.go(end, handler)
                self.now = handler
                self.run(s.v[1], leave, again)
                self.go(end)
                self.now = end
            elif k == 'label':
                b = self.label(s.v)
                self.go(b)
                self.now = b
            elif k in ('goto', 'break', 'continue'):
                self.go(self.label(s.v) if k == 'goto' else leave if k == 'break' else again)
                self.now = self.block()
            elif k in ('return', 'fault', 'throw', 'rethrow', 'badcast'):
                for x in s.a: self.expression(x)
                self.now = self.block()
            elif k in ('case', 'default'): pass
            else: raise Unsupported('statement ' + k)

    # ---- reaching definitions -------------------------------------------------------------------
    def solve(self):
        cuts, accesses = {}, []
        for b in self.blocks:
            for a, _ in b.events:
                cuts.setdefault(a.store, set()).update((a.lo, a.lo + a.size))
        atoms, first = {}, {}
        for store, points in cuts.items():
            points = sorted(points)
            first[store] = {p: len(atoms) + i for i, p in enumerate(points)}
            for i, p in enumerate(points): atoms[len(atoms)] = (store, p)

        def span(a): return range(first[a.store][a.lo], first[a.store][a.lo + a.size])
        empty = {}
        def matters(a, row):
            """What a use reads: not the room between the fields of a struct."""
            holes = self.holes(a.agg) if self.holes and a.agg else ()
            if not holes: return row
            points = sorted(cuts[a.store])
            at = {first[a.store][p]: i for i, p in enumerate(points)}
            return [t for t in row if not all(x - a.lo in holes for x in range(points[at[t]], points[at[t] + 1]))]
        spans, last, early = {}, {}, set()  # early: read in some block before that block sets it
        for b in self.blocks:
            mine = last[b] = {}
            for a, kind in b.events:
                row = spans[id(a)] = spans.get(id(a)) or span(a)
                if kind == 'd':
                    for t in row: mine[t] = a
                else:
                    if a.agg and self.holes: row = empty[id(a)] = matters(a, row)
                    early.update(t for t in row if t not in mine)
        definitions, mask, work = [], {}, {}
        for b in self.blocks:
            gen, kill = 0, []
            for t, a in last[b].items():
                if t not in early: continue
                bit = 1 << len(definitions)
                definitions.append(a)
                mask[t] = mask.get(t, 0) | bit
                gen |= bit
                kill.append(t)
            work[b] = (gen, kill)
        work = {b: (gen, sum(mask[t] for t in kill)) for b, (gen, kill) in work.items()}
        came = {b: 0 for b in self.blocks}
        queue, waiting = list(self.blocks), set(self.blocks)
        while queue:
            b = queue.pop(0)
            waiting.discard(b)
            gen, kill = work[b]
            out = gen | came[b] & ~kill
            for t in b.to:
                if out & ~came[t]:
                    came[t] |= out
                    if t not in waiting: waiting.add(t); queue.append(t)
        group = {}

        def find(x):
            while group[x] is not x: group[x] = group[group[x]]; x = group[x]
            return x
        self.unset = set()
        every = {}
        for b in self.blocks:
            for a, _ in b.events: every[id(a)] = a; group.setdefault(a, a)
        self.reaching = {}
        for b in self.blocks:
            now, here = came[b], {}
            for a, kind in b.events:
                if kind == 'd':
                    for t in spans[id(a)]: here[t] = a
                    continue
                found = self.reaching.setdefault(id(a), set())
                for t in empty.get(id(a)) or spans[id(a)]:
                    if t in here: rows = (here[t],)
                    else:
                        bits, rows = now & mask.get(t, 0), []
                        while bits:
                            low = bits & -bits
                            rows.append(definitions[low.bit_length() - 1])
                            bits ^= low
                        if not rows: self.unset.add(id(a))
                    for d in rows:
                        found.add(id(d))
                        x, y = find(a), find(d)
                        if x is not y: group[x] = y
        parts = {}
        for a in every.values(): parts.setdefault(find(a), []).append(a)
        self.vars = []
        for rows in parts.values():
            lo, hi = min(a.lo for a in rows), max(a.lo + a.size for a in rows)
            v = Var(rows[0].store, lo, hi - lo)
            v.accesses = rows
            v.cuts = tuple(sorted({p for a in rows for p in (a.lo, a.lo + a.size)} - {lo, hi}))
            for a in rows: a.var = v
            self.vars.append(v)
        for name, a in self.entry.items(): a.var.param = name
        self.every = every
