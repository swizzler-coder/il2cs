"""Runs a function as it was decompiled and as it was recovered on the same made-up data and compares everything the rest of the game could notice:
calls with their arguments, writes to memory, exceptions and results. After every call all of memory may have changed, as in the real game."""
import math
import random
import re
import struct
from .flow import clone, everything, lists, nodes, snapshot
from .lift import Failure, bare, strip_numbers
from .lower import N
from .write import Writer

HEAP, FRAME, TAG, KLASS, CODE, OWN, TREE = (1 << k for k in (40, 44, 45, 46, 47, 48, 50))
STEP = 0x100000
SIZE = {'b': 1, 'i1': 1, 'u1': 1, 'i2': 2, 'u2': 2, 'i4': 4, 'u4': 4, 'i8': 8, 'u8': 8, 'f4': 4, 'f8': 8, 'p': 8}
PRIMITIVE = {2: 'b', 3: 'u2', 4: 'i1', 5: 'u1', 6: 'i2', 7: 'u2', 8: 'i4', 9: 'u4', 10: 'i8', 11: 'u8', 12: 'f4', 13: 'f8', 24: 'i8', 25: 'u8'}
CTYPE = {'float': 'f4', 'double': 'f8', 'bool': 'b', 'sbyte': 'i1', 'char': 'i1', 'byte': 'u1', 'undefined1': 'u1', 'undefined': 'u1', 'short': 'i2', 'ushort': 'u2', 'undefined2': 'u2', 'wchar16': 'u2',
         'int': 'i4', 'uint': 'u4', 'undefined4': 'u4', 'longlong': 'i8', 'ulonglong': 'u8', 'undefined8': 'u8', 'long': 'i4', 'ulong': 'u4'}
NOTHING = (0, 0)


class Stop(Exception):
    """This run says nothing."""


class Thrown(Exception):
    """The program itself throws."""


class Differs(Exception):
    """The recovered code does something else."""


def mask(size): return (1 << 8 * size) - 1


def signed(bits, size): return bits - (1 << 8 * size) if bits >> 8 * size - 1 & 1 else bits


def decode(bits, kind):
    size = SIZE[kind]
    bits &= mask(size)
    if kind[0] == 'f': return struct.unpack('<f' if size == 4 else '<d', bits.to_bytes(size, 'little'))[0]
    return signed(bits, size) if kind[0] == 'i' else bits


def encode(x, kind):
    size = SIZE[kind]
    if kind[0] == 'f':
        if x != x: return 0x7FC00000 if size == 4 else 0x7FF8000000000000
        try: return int.from_bytes(struct.pack('<f' if size == 4 else '<d', x), 'little')
        except OverflowError: return (0x7F800000 if x > 0 else 0xFF800000)
    return int(x) & mask(size)


class Data:
    """What memory holds before anybody writes to it."""
    def __init__(self, world, seed):
        self.w, self.r, self.memory, self.objects, self.tags, self.length, self.kind, self.unit = world, random.Random(seed), {}, 0, {}, {}, {}, {}
        self.still = set()  # structs that were handed over by value: nobody else knows them
        self.fixed = set()  # what never changes: readonly static fields
        self.seed, self.guess = seed, True  # do calls change what an unclear argument points at?
        self.special = ()  # the numbers that the code asks for
        self.raw = False  # compare with the code before its checks were taken out

    def tag(self, key):
        if key not in self.tags:
            self.tags[key] = a = TAG + (len(self.tags) + 1) * STEP
            if isinstance(key, tuple) and key[0] == 'statics' and key[1][0] == 'def': self.fixed.update(a + i for i in self.w.fixed(key[1]))
        return self.tags[key]

    def names(self, key):
        """Is this the address of something that only says which method or type is meant?"""
        k = next((k for k, v in self.tags.items() if v == key - key % STEP), None)
        return k == 'method' or isinstance(k, tuple) and k[0] in ('method', 'class')

    def exception(self):
        if 'exception' not in self.tags: self.tags['exception'] = self.object()
        return self.tags['exception']

    def object(self):
        self.objects += 1
        return HEAP + self.objects * STEP

    def number(self, kind):
        r = self.r
        if kind == 'b': return r.randrange(2)
        if kind == 'p' or kind == 'u8': return 0 if r.random() < 0.06 else self.object()
        if kind[0] == 'f': return encode(r.choice((0.0, 1.0, -1.0, 0.5, r.uniform(-9, 9), r.uniform(-9, 9), r.uniform(-900, 900), r.uniform(0, 1))), kind)
        if kind == 'length': return r.choice((0, 1, 2, 3, 4, 5, 7, r.randrange(12)))
        if self.special and r.random() < 0.5: return encode(r.choice(self.special), kind)
        return encode(r.choice((0, 1, 1, 2, 3, 4, r.randrange(12), r.randrange(300), -1 if kind[0] == 'i' else 5)), kind)

    def value(self, kind):
        """Bits of a fresh value; a tuple is a struct: ((offset, kind), …), size."""
        if isinstance(kind, str): return self.number(kind)
        out = 0
        for at, k in kind[0]: out |= self.number(k) << 8 * at
        return out

    def fill(self, key, version, size, kind):
        """Makes up the bytes at an address that nobody has read yet."""
        if KLASS <= key < CODE:  # the class of an object: its depth, its base classes, or its methods
            at = (key - KLASS) % STEP
            value = 200 if at == self.w.vtable - 8 else TREE + key - at - KLASS if at in (0xC8, 0x40) else CODE + (key - KLASS)
        elif TREE <= key < TREE << 1: value = key - key % STEP
        elif TAG <= key < KLASS and key % STEP == self.w.vtable - 8: value = 5
        elif TAG <= key < KLASS and key % STEP == 0x40: value = key - 0x40
        elif TAG <= key < KLASS and key % STEP in (0x20, 0xC0, 0x38) and self.names(key): value = key - key % STEP  # what a generic method knows about its types
        elif HEAP <= key < FRAME and key % STEP < 8:
            base = key - key % STEP
            return self.put(base, 0, 8, KLASS + base - HEAP)
        elif HEAP <= key < FRAME and key % STEP == 0x18 and size == 8 and kind != 'p': value = self.number('length')  # so that loops over an array end
        else: value = self.value(kind)
        self.put(key, version, size, value)

    def put(self, key, version, size, value):
        for i in range(size): self.memory.setdefault((key + i, version), value >> 8 * i & 255)

    def stable(self, a): return a >= KLASS or a in self.fixed or HEAP <= a < FRAME and (a % STEP < 16 or a - a % STEP in self.still)

    def byte(self, a, version, size, kind, at):
        """One byte of a value of this size and kind that starts at 'at'."""
        if self.stable(a): version = 0
        if (a, version) not in self.memory: self.fill(at, version, size, kind)
        if (a, version) not in self.memory: self.put(a, version, 1, 0)  # behind the class of an object, which was all there was to make up
        return self.memory[a, version]


class Event:
    __slots__ = ('kind', 'key', 'args', 'result', 'out', 'writes', 'free', 'name', 'used', 'size', 'changes', 'thrown')

    def __init__(self, kind, key, name): self.kind, self.key, self.name, self.args, self.result, self.out, self.writes, self.free, self.used, self.size, self.changes, self.thrown = kind, key, name, [], NOTHING, {}, {}, False, False, 8, None, False


class Run:
    """Memory and events of one execution. The first run writes the trace, the second follows it."""
    def __init__(self, data, trace=None):
        self.data, self.trace, self.following, self.position = data, trace if trace is not None else [], trace is not None, 0
        self.memory, self.version, self.fresh, self.places, self.left, self.complete = {}, 0, set(), 0, 6000, True
        self.writes, self.gaps, self.fails = {}, set(), None

    def room(self):
        self.places += 1
        return (OWN if self.following else FRAME) + self.places * 2 * STEP + STEP

    def local(self, a): return FRAME <= a < TAG or OWN <= a < OWN << 1

    def base(self, a, size, kind, at):
        if HEAP <= a < FRAME:
            o = a - a % STEP
            if o in self.data.length and 0x18 <= a - o < 0x20: return self.data.length[o] >> 8 * (a - o - 0x18) & 255
            if o in self.fresh and a - o >= 8: return 0
        return self.data.byte(a, self.version, size, kind, at)

    def read(self, a, size, kind):
        bits, undefined = 0, 0
        for i in range(size):
            b = self.memory.get(a + i)
            if b is None: b = -1 if self.local(a + i) else self.base(a + i, size, kind, a)
            if b < 0: undefined |= 255 << 8 * i
            else: bits |= b << 8 * i
        return bits, undefined

    def write(self, a, size, value, kind=None):
        bits, undefined = value
        seen = not self.local(a)
        for i in range(size):
            b = -1 if undefined >> 8 * i & 255 else bits >> 8 * i & 255
            if self.following and isinstance(kind, tuple) and kind[0] and not any(o <= i < o + SIZE.get(k, 8) for o, k in kind[0]): b = -2  # between the fields
            self.memory[a + i] = b
            if seen: self.writes[a + i] = b

    def forget(self):
        """The code that was called may have changed everything."""
        self.version += 1
        self.memory = {a: b for a, b in self.memory.items() if self.local(a) or a - a % STEP in self.data.still}
        self.writes = {}
        self.fresh = set()

    def same_writes(self, before, private):
        """Compares what both runs have written since the last call."""
        for a in before.keys() | self.writes.keys():
            if any(p <= a < p + STEP for p in private): continue
            x = before[a] if a in before else self.base(a, 1, 'u1', a)
            y = self.writes[a] if a in self.writes else self.base(a, 1, 'u1', a)
            if x >= 0 and x != y and y != -2 and a not in self.gaps: raise Differs('memory at %s: %s instead of %s' % (self.name(a), y, x))

    def name(self, a):
        if HEAP <= a < FRAME: return 'object %d + 0x%X' % ((a - HEAP) // STEP, a % STEP)
        for k, v in self.data.tags.items():
            if v <= a < v + STEP: return '%s + 0x%X' % (str(k)[:80], a % STEP)
        return hex(a)


class Machine:
    """Executes statements. Without a lift the types are those of the decompiled C, with one those that the C# will have."""
    def __init__(self, world, run, lift=None, low=None):
        self.w, self.run, self.l, self.low, self.home = world, run, lift, low, {}
        self.writer = Writer(lift) if lift else None
        self.catching, self.wants, self.private, self.names, self.about = [], None, [], None, lift

    # ---- types ----------------------------------------------------------------------------------
    def kind_of(self, t):
        w = self.w
        if t is None: return None
        if t[0] == 'ptr' or w.is_reference(t) or t[0] == 'var': return 'p'
        k = w.primitive(t)
        if k in PRIMITIVE: return PRIMITIVE[k]
        return tuple((o, self.kind_of(x) or 'u8') for o, s, x, *_ in w.leaves(t) if x != t), w.size(t)  # a struct without fields is its own only part

    def ckind(self, c):
        w = self.w
        if c in CTYPE: return CTYPE[c]
        if c.endswith('*'): return 'p'
        if w.is_struct(c): return self.kind_of(w.types[c])
        t = w.tree(c) if c else None
        if t and t[0] != 'ptr': return self.kind_of(t)
        size = w.csize(c) if c else 8
        return {1: 'u1', 2: 'u2', 4: 'u4'}.get(size, 'u8' if size <= 8 else ((), size))

    def kind(self, n):
        if n.k in ('ref', 'addr', 'raw'): return 'p'
        if n.k == 'kept': return n.v[1]
        if self.l:
            t = self.l.typ(n)
            if t and t[0] == 'ptr' and self.holds(n): t = t[1]
            if t and t[0] in ('class', 'statics'): return 'p'
            if t: return self.kind_of(t)
        elif n.k == 'bin' and n.v in ('+', '-', '*', '/'):
            rows = [self.kind(x) for x in n.a if x.k != 'num']
            for f in ('f8', 'f4'):
                if f in rows: return f
        return self.ckind(n.c)

    def width(self, kind): return SIZE[kind] if isinstance(kind, str) else kind[1]

    # ---- places ---------------------------------------------------------------------------------
    def holds(self, n):
        """Is this a local that points at the value it stands for?"""
        if n.k != 'cell' or n.v.var is None: return False
        v = n.v.var
        if v.type and v.type[0] == 'ptr' or self.kept(v): return True
        return bool(v.param and v.type and self.w.is_value(v.type) and self.low and self.low.local.get(v.param, '').endswith('*'))

    def kept(self, v):
        """Is this local a struct that the C code only had a pointer to?"""
        return bool(self.l and v and not v.param and v.size == 8 and v.type and v.type[0] != 'ptr' and self.w.is_value(v.type) and any((a.c or '').endswith('*') for a in v.accesses))

    def store(self, n):
        key = n.v.var if n.v.var is not None else n.v.store
        if key not in self.home: self.home[key] = self.run.room()
        return self.home[key] + n.v.lo - (key.lo if n.v.var is not None else 0)

    def address(self, n, late=False):
        if n.k == 'cell': return self.store(n)
        if n.k == 'load':
            base = self.raw(n.a[0])
            if base[1]: raise Stop('address from nowhere')
            a = base[0]
            if a < 0x10000 and not self.l and n.v[1] == (1,) and n.v[0] < 0 and a + n.v[0] >= 0 and strip_numbers(n.a[1]).k == 'addr':  # offset + pointer
                index, a = a, self.value(n.a[1])[0]
                n = N('load', [n.a[1], N('raw', [], index, 'longlong')], n.v, n.c)
                if HEAP <= a < FRAME and a % STEP == 0x20 and not (index + n.v[0]) % n.v[2]: self.inside(a - 0x20, (index + n.v[0]) // n.v[2])
            if a < 0x10000:
                if not late: raise Thrown('null')
                a = -1 << 40
            array = a if n.v[1] and 0x20 <= n.v[0] and (n.v[0] < 0x20 + n.v[1][0] or self.l and self.run.data.raw and len(n.v[1]) == 1) and self.kind(strip_numbers(n.a[1])) != 'b' and HEAP <= a < FRAME and a % STEP == 0 else None
            if self.l and self.run.data.raw and not n.v[1] and n.v[0] >= 0x20 and HEAP <= a < FRAME and a % STEP == 0:  # an element whose number is known
                t = self.l.typ(n.a[0])
                if t and t[0] == 'array':
                    if late: self.later = a, (n.v[0] - 0x20) // self.w.size(t[1])
                    else: self.inside(a, (n.v[0] - 0x20) // self.w.size(t[1]))
            a += n.v[0]
            for x, scale in zip(n.a[1:], n.v[1]):
                v, k = self.value(x), self.kind(x)
                k = k if isinstance(k, str) else 'i8'
                if k[0] == 'f': k = 'i' + k[1:]  # a whole number that was kept in the place of a fraction
                if v[1] & mask(SIZE[k]): raise Stop('index from nowhere')
                if array:  # the test of the index is only left out of the C text
                    at = v[0] + (n.v[0] - 0x20) // scale
                    if late: self.later = array, at
                    else: self.inside(array, at)
                    array = None
                a += (v[0] if k == 'p' else decode(v[0], k)) * scale
            return a & mask(8) if a > 0 else 0
        if n.k == 'statics': return self.run.data.tag(('statics', n.v))
        a = self.run.room()  # the address of a value that is in no local
        k = self.kind(n)
        self.run.write(a, self.width(k), self.value(n))
        return a

    def inside(self, array, index):
        if index & 0xffffffff >= self.run.read(array + 0x18, 8, 'u8')[0] & 0xffffffff: raise Thrown('range')

    def raw(self, n):
        """The address in a pointer."""
        while n.k == 'cast' and (n.c.endswith('*') or n.c in ('longlong', 'ulonglong', 'undefined8')): n = n.a[0]
        if n.k == 'cell':
            if self.l and not self.holds(n) and self.w.is_value(self.l.typ(n)) and self.l.typ(n)[0] != 'ptr' and not self.w.primitive(self.l.typ(n)): return self.store(n), 0  # a field of a local
            return self.run.read(self.store(n), 8, 'p')
        return self.value(n)

    def member(self, n):
        """A field of a struct that is a value, or None."""
        x = n.a[0]
        while x.k == 'cast': x = x.a[0]
        if not self.l or x.k in ('cell', 'load', 'ref', 'addr', 'statics', 'class', 'unbox'): return None
        t = self.l.typ(x)
        if not t or t[0] == 'ptr' or not self.w.is_value(t): return None
        bits, undefined = self.value(x)
        return bits >> 8 * n.v[0] & mask(n.v[2]), undefined >> 8 * n.v[0] & mask(n.v[2])

    # ---- values ---------------------------------------------------------------------------------
    def number(self, n, want):
        want = want if isinstance(want, str) else 'i8' if want is None else None
        if want is None: return int(n.v) & mask(8)
        if isinstance(n.v, float): return encode(n.v, want if want[0] == 'f' else 'f4')
        if want[0] == 'f' and n.c == 'real': return encode(float(n.v), want)
        return int(n.v) & mask(SIZE[want])

    def convert(self, value, have, want):
        """Bits of a value in another width."""
        if not isinstance(have, str) or not isinstance(want, str) or SIZE[have] >= SIZE[want]:
            size = self.width(want)
            return value[0] & mask(size), value[1] & mask(size)
        if value[1] & mask(SIZE[have]): return 0, mask(SIZE[want])
        return (encode(decode(value[0], have), want) if have[0] == 'i' and want[0] != 'f' else value[0] & mask(SIZE[have])), 0

    def as_kind(self, n, want):
        """A value where this kind is needed."""
        if n.k in ('num', 'null', 'zero') or n.k == 'typed' and n.a[0].k in ('num', 'null'):
            return (self.number(n, want), 0) if n.k == 'num' else (0, 0) if n.k != 'typed' else self.as_kind(n.a[0], want)
        if n.k == 'cond' and not isinstance(want, tuple): return self.as_kind(n.a[1] if self.truth(n.a[0]) else n.a[2], want)
        if not self.l and want in ('f4', 'f8') and n.k in ('bin', 'un') and n.v in ('+', '-', '*', '/') and n.c == 'undefined%d' % SIZE[want]: return self.binary(n, want) if n.k == 'bin' else self.unary(n, want)  # C does not say that these bits are a fraction
        return self.convert(self.value(n), self.kind(n), want)

    def busy(self, n): return n.k in ('call', 'icall', 'pcall', 'vcall', 'new', 'setx', 'comma', 'exchange') or any(self.busy(x) for x in n.a)

    def truth(self, n):
        k = self.kind(n)
        bits, undefined = self.as_kind(n, k) if n.k == 'num' else self.value(n)
        size = self.width(k)
        if undefined & mask(size): raise Stop('decision from nowhere')
        return bool(bits & mask(size))

    def value(self, n):
        k, run = n.k, self.run
        if k == 'cell':
            kind = self.kind(n)
            if self.holds(n):
                a = run.read(self.store(n), 8, 'p')
                if a[1]: raise Stop('address from nowhere')
                if a[0] < 0x10000: raise Thrown('null')
                return run.read(a[0], self.width(kind), kind)
            return run.read(self.store(n), n.v.size, kind if self.width(kind) == n.v.size else ((), n.v.size) if n.v.size > 8 else 'u%d' % n.v.size if n.v.size in (1, 2, 4, 8) else ((), n.v.size))
        if k == 'load':
            inside = self.member(n)
            if inside: return inside
            kind = self.kind(n)
            size = n.v[2]
            if self.width(kind) != size: kind = 'u%d' % size if size in (1, 2, 4, 8) else ((), size)
            a = self.address(n)
            r = run.read(a, size, kind)
            if n.v[0] == 24 and size == 8 and HEAP <= a < FRAME and a % STEP == 0x18 and not n.v[1] and not r[1]:  # an array never changes its length
                t = self.l.typ(n.a[0]) if self.l else n.a[0].c
                if t and (t[0] == 'array' if self.l else re.search(r'_array(__\d+)?\*$', t)): run.data.length.setdefault(a - 0x18, r[0])
            return r
        if k == 'num': return self.number(n, self.kind(n) if n.c not in ('int', 'real') else 'f4' if isinstance(n.v, float) else 'i8'), 0
        if k in ('null', 'zero'): return NOTHING
        if k == 'raw': return n.v, 0
        if k == 'kept': return n.v[0]
        if k in ('text', 'class', 'method', 'code', 'fieldref'): return run.data.tag((k, n.v if k != 'code' else n.v.name)), 0
        if k == 'typeref': return run.data.tag(('class', n.v)) + 0x20, 0
        if k == 'statics': return run.data.tag(('statics', n.v)), 0
        if k in ('ref', 'addr'):
            if n.a[0].k == 'cell' and self.holds(n.a[0]): return run.read(self.store(n.a[0]), 8, 'p')
            return self.address(n.a[0]), 0
        if k == 'typed': return self.as_kind(n.a[0], self.kind_of(n.v))
        if k == 'cast':
            want = self.kind(n) if self.l else self.ckind(n.c)
            if n.a[0].k == 'num': return self.number(n.a[0], want if want != 'p' else 'u8'), 0
            return self.convert(self.value(n.a[0]), self.kind(n.a[0]), want)
        if k == 'conv': return self.conversion(self.as_kind(n.a[0], self.ckind(n.v)), self.ckind(n.v), self.ckind(n.c))
        if k == 'cond': return self.as_kind(n.a[1] if self.truth(n.a[0]) else n.a[2], self.kind(n))
        if k == 'un': return self.unary(n)
        if k == 'bin': return self.binary(n)
        if k == 'math': return self.math(n)
        if k == 'concat':
            high, low = n.v
            a, b = self.value(n.a[0]), self.value(n.a[1])
            if n.a[1].k == 'num': b = self.number(n.a[1], 'u%d' % low if low in (1, 2, 4, 8) else None), 0
            return (a[0] & mask(high)) << 8 * low | b[0] & mask(low), (a[1] & mask(high)) << 8 * low | b[1] & mask(low)
        if k == 'sub':
            x = self.value(n.a[0])
            return x[0] >> 8 * n.v[0] & mask(n.v[1]), x[1] >> 8 * n.v[0] & mask(n.v[1])
        if k == 'part':
            t, path, _ = n.v
            x, at, size = self.value(n.a[0]), 0, 0
            for name, owner in path:
                row = next(r for r in self.w.layout(owner or t) if r[1] == name)
                at, t = at + row[0], row[2]
            size = self.w.size(t)
            return x[0] >> 8 * at & mask(size), x[1] >> 8 * at & mask(size)
        if k == 'make':
            bits, undefined = 0, 0
            for x, row in zip(n.a, self.w.layout(n.v)):
                kind = self.kind_of(row[2])
                v = self.as_kind(x, kind)
                bits |= (v[0] & mask(self.width(kind))) << 8 * row[0]
                undefined |= (v[1] & mask(self.width(kind))) << 8 * row[0]
            return bits, undefined
        if k == 'vec':
            op, t, how = n.v
            given, bits, undefined = [self.value(x) if h == 'v' else self.as_kind(x, 'f4') for x, h in zip(n.a, how)], 0, 0
            for row in self.w.layout(t):
                x, u = self.component(op, [(v[0] >> 8 * row[0] & mask(4), v[1] >> 8 * row[0] & mask(4)) if h == 'v' else v for v, h in zip(given, how)])
                bits, undefined = bits | (x & mask(4)) << 8 * row[0], undefined | (u & mask(4)) << 8 * row[0]
            return bits, undefined
        if k == 'box':
            t = n.v
            kind = self.kind_of(t) if t else self.kind(n.a[0])
            v = self.as_kind(n.a[0], kind)
            a = self.allocate('box', t)
            run.write(a + 0x10, self.width(kind), v)
            return a, 0
        if k == 'unbox':
            a = self.value(n.a[0])
            if a[1]: raise Stop('address from nowhere')
            if not a[0]: raise Thrown('null')
            return a[0] + 0x10, 0
        if k == 'unboxed':
            a, kind = self.value(n.a[0]), self.kind_of(n.v)
            if a[1]: raise Stop('address from nowhere')
            if not a[0]: raise Thrown('null')
            if self.l and not self.belongs(a[0], n.v): raise Thrown('badcast')
            return run.read(a[0] + 0x10, self.width(kind), kind)
        if k in ('as', 'is', 'castclass'):
            a = self.value(n.a[0])
            if a[1] & mask(8): raise Stop('object from nowhere')
            r = a[0] if a[0] and self.belongs(a[0], n.v) else 0
            if k == 'castclass' and a[0] and not r: raise Thrown('badcast')
            return (int(bool(r)) if k == 'is' else r), 0
        if k == 'new0' or k == 'bare': return self.allocate('new', n.v), 0
        if k == 'newarr':
            size = self.as_kind(n.a[0], 'i4')
            if size[1]: raise Stop('size from nowhere')
            a = self.allocate('array', n.v)
            run.data.length.setdefault(a, size[0] & 0xFFFF)
            run.data.unit[a] = self.width(self.kind_of(n.v[1]))
            for i, x in enumerate(n.a[1:]):
                k = self.kind_of(n.v[1])
                run.write(a + 0x20 + i * self.width(k), self.width(k), self.as_kind(x, k))
            return a, 0
        if k == 'exchange':
            at = self.address(n.a[0])
            old, new = self.as_kind(n.a[2], 'p'), self.as_kind(n.a[1], 'p')  # nobody else changes it in the meantime
            run.write(at, 8, new)
            return old
        if k == 'event':
            value = N('call', [clone(n.a[0]), n.a[1]], n.v[1], 'Delegate*')
            value = self.value(N('castclass', [value], n.v[2], 'Delegate*') if n.v[2] else value)
            run.write(self.address(n.a[0]), 8, value)
            return 0, 0
        if k == 'new': return self.construct(n)
        if k == 'caught':
            if not self.catching: raise Stop('caught outside')
            return self.catching[-1], 0
        if k == 'setx':
            old = self.value(n.a[0]) if n.v == 'post' else None
            self.set(n)
            return old or self.value(n.a[0])
        if k == 'comma':
            for x in n.a[:-1]: self.value(x)
            return self.value(n.a[-1])
        if k == 'call': return self.call(n)
        if k in ('icall', 'pcall', 'vcall'): return self.indirect(n)
        if k in ('throw', 'fault', 'badcast', 'rethrow'): self.leave(n)
        raise Stop('expression ' + k)

    def belongs(self, a, t):
        """Is this object of that class? Made up, but always the same answer."""
        known = self.run.data.kind.get(a)
        if known: return self.w.derives(known, t) if t and known[0] != 'var' and t[0] != 'var' else True
        return random.Random(repr((self.run.data.seed, a, t if t and not (len(t) > 2 and t[2]) else t and t[:2]))).random() < 0.7

    def conversion(self, value, have, want):
        if value[1] & mask(SIZE[have]): return 0, mask(SIZE[want])
        x = decode(value[0], have)
        if want[0] == 'f': return encode(float(x), want), 0
        if have[0] == 'f':
            if x != x or abs(x) >= 2.0 ** (8 * SIZE[want] - 1): return 1 << 8 * SIZE[want] - 1, 0
            return encode(math.trunc(x), want), 0
        return encode(x, want), 0

    def unary(self, n, k=None):
        k = k or self.kind(n)
        if n.v == '!': return int(not self.truth(n.a[0])), 0
        v = self.as_kind(n.a[0], k)
        if v[1] & mask(SIZE[k]): return 0, mask(SIZE[k])
        x = decode(v[0], k)
        return encode(-x if n.v == '-' else ~x, k), 0

    def shared_kind(self, n):
        """The kind in which two values are compared."""
        a, b = n.a
        for x, y in ((a, b), (b, a)):  # tests of the exponent bits
            if x.k == 'cast' and x.a[0].k == 'math' and x.a[0].v == 'ABS' and y.k == 'num' and isinstance(y.v, int) and y.v > 0x7F000000: return 'u8' if self.kind(x.a[0]) == 'f8' else 'u4'
        if self.l:
            l, w = self.l, self.w
            ta, tb = l.typ(a), l.typ(b)
            strip = lambda t: t[1] if t and t[0] == 'ptr' and t[1] and self.w.is_value(t[1]) else t
            if any(t and (w.is_reference(t) or t[0] in ('ptr', 'class')) for t in (ta, tb)) and n.v in ('==', '!='): return 'p'
            ta, tb = strip(ta), strip(tb)
            if ('prim', 2) in (ta, tb): return 'b'
            if n.v in ('<', '>', '<=', '>=') and (w.is_enum(ta) or w.is_enum(tb)) and l.unsigned(n): return self.kind_of(self.writer.common(n, ta, tb))
            if ta and w.is_enum(ta) and (tb == ta or b.k == 'num'): return self.kind_of(ta)
            if tb and w.is_enum(tb) and a.k == 'num': return self.kind_of(tb)
            t = self.writer.common(n, ta, tb)
            if t is None:  # structs around a single value are compared by that value
                only = [w.leaves(x) for x in (ta, tb) if x and x[0] == 'def' and w.is_value(x)]
                if len(only) == 2 and len(only[0]) == 1 and only[0][0][2] == only[1][0][2] and len(only[1]) == 1: t = only[0][0][2]
            if t is None: raise Stop('comparison of unknown types')
            return self.kind_of(t)
        ka, kb = (None if x.k == 'num' and x.c in ('int', 'real') else self.kind(x) for x in n.a)
        ka, kb = ('u' + k[1:] if isinstance(k, str) and k[0] == 'i' and x.c in self.w.unsigned_enums and n.v in ('<', '>', '<=', '>=') else k for k, x in zip((ka, kb), n.a))
        if ka is None or kb is None: return ka or kb or ('f4' if any(isinstance(x.v, float) for x in n.a) else 'i8')
        for f in ('f8', 'f4'):
            if f in (ka, kb): return f
        if not isinstance(ka, str) or not isinstance(kb, str): return ka
        size = max(SIZE[ka], SIZE[kb], 4)
        return ('u' if any(SIZE[k] == size and k[0] in 'up' for k in (ka, kb)) else 'i') + str(size)

    def component(self, op, given):
        if len(given) == 1: return given[0][0] ^ 0x80000000, given[0][1]
        return self.binary(N('bin', [N('kept', [], (v, 'f4')) for v in given], op, 'float'), 'f4')

    def binary(self, n, want=None):
        op = n.v
        if op in ('&&', '||'):
            a = self.truth(n.a[0])
            return int((a and self.truth(n.a[1])) if op == '&&' else (a or self.truth(n.a[1]))), 0
        test = op in ('==', '!=', '<', '>', '<=', '>=')
        k = want or (self.shared_kind(n) if test else self.kind(n))
        if not isinstance(k, str): raise Stop('arithmetic on structs')
        if test and k in ('u4', 'u8') and any(x.k == 'num' and isinstance(x.v, float) for x in map(strip, n.a)): k = 'f%s' % k[1]  # C does not say that these bits are a fraction
        if k == 'p': k = 'u8'
        a = self.as_kind(n.a[0], k)
        b = self.as_kind(n.a[1], k if op not in ('<<', '>>') else 'i4')
        size = SIZE[k]
        if (a[1] | (b[1] & mask(4) if op in ('<<', '>>') else b[1])) & mask(size):
            if op == '&' and not a[1] and not a[0] & b[1] or op == '&' and not b[1] and not b[0] & a[1]: return a[0] & b[0], 0
            if op in '&|^': return (a[0] & b[0] if op == '&' else a[0] | b[0] if op == '|' else a[0] ^ b[0]), a[1] | b[1]
            return 0, mask(1 if test else size)
        if op in '&|^': return (a[0] & b[0] if op == '&' else a[0] | b[0] if op == '|' else a[0] ^ b[0]) & mask(size), 0
        if op in ('<<', '>>'):
            by = b[0] & (63 if size == 8 else 31)
            x = decode(a[0], k)
            return encode(x << by if op == '<<' else x >> by, k), 0
        if test and k in ('u8', 'i8'):
            for p, q in ((a[0], b[0]), (b[0], a[0])):
                if (KLASS <= p < CODE or TREE <= p < TREE << 1) and TAG <= q < KLASS:  # is the object of that class?
                    c = next((t[1] for t, v in self.run.data.tags.items() if v == q and t[0] == 'class'), None)
                    if c is not None: return int(self.belongs(HEAP + p - (KLASS if p < CODE else TREE), c) == (op == '==')), 0
        x, y = decode(a[0], k), decode(b[0], k)
        if test: return int({'==': x == y, '!=': x != y, '<': x < y, '>': x > y, '<=': x <= y, '>=': x >= y}[op]), 0
        if k[0] == 'f':
            if op == '+': r = x + y
            elif op == '-': r = x - y
            elif op == '*': r = x * y
            elif op == '/': r = x / y if y else math.nan if x != x or not x else math.copysign(math.inf, x) * math.copysign(1, y)
            else: raise Stop('fraction ' + op)
            return encode(r, k), 0
        if op == '+': r = x + y
        elif op == '-': r = x - y
        elif op == '*': r = x * y
        elif not y: raise Thrown('division')
        else:
            q = abs(x) // abs(y) * (1 if (x < 0) == (y < 0) else -1)
            r = q if op == '/' else x - q * y
        return encode(r, k), 0

    def math(self, n):
        k = self.kind(n)
        inner = [self.kind(x) if x.k != 'num' else k for x in n.a]
        if n.v == 'NAN':
            v = self.as_kind(n.a[0], inner[0])
            return int(decode(v[0], inner[0] if isinstance(inner[0], str) and inner[0][0] == 'f' else 'f4') != decode(v[0], inner[0] if isinstance(inner[0], str) and inner[0][0] == 'f' else 'f4')), 0
        if not isinstance(k, str): raise Stop('math')
        rows = [self.as_kind(x, k) for x in n.a]
        if any(v[1] & mask(SIZE[k]) for v in rows): return 0, mask(SIZE[k])
        if n.v == 'ABS': return rows[0][0] & (mask(SIZE[k]) >> 1) if k[0] == 'f' else encode(abs(decode(rows[0][0], k)), k), 0
        name = re.sub(r'^.*(Math|math|Mathf)_', '', n.v).lower().rstrip('f')
        name = {'ceiling': 'ceil', 'truncate': 'trunc', 'ceiltoint': 'ceil', 'floortoint': 'floor', 'roundtoint': 'round'}.get(name, name)
        if name in ('floor', 'ceil', 'trunc') and k[0] == 'f':
            x = decode(rows[0][0], k)
            return encode(x if x != x or abs(x) >= 2.0 ** 52 else float(getattr(math, name)(x)), k), 0
        if name == 'fmod' and k[0] == 'f':
            x, y = decode(rows[0][0], k), decode(rows[1][0], k)
            return encode(math.fmod(x, y) if y and x == x and abs(x) != math.inf else math.nan, k), 0
        if name == 'sqrt' and k[0] == 'f':
            x = decode(rows[0][0], k)
            return encode(math.sqrt(x) if x >= 0 else math.nan, k), 0
        x = random.Random(repr((name, [decode(v[0], k) for v in rows])))
        return encode(x.uniform(-9, 9) if k[0] == 'f' else x.randrange(9), k), 0

    # ---- calls ----------------------------------------------------------------------------------
    def allocate(self, kind, t):
        run = self.run
        key = kind, self.plain(t)
        if not run.following:
            e = Event(kind, key, str(t))
            e.free, e.result = True, (run.data.object(), 0)
            run.trace.append(e)
        else:
            e = None
            for x in run.trace[max(0, run.position - 40):]:
                if x.kind == kind and not x.used and x.key == key: e = x; break
                if not x.free and x.kind not in ('new', 'box', 'array') and run.trace.index(x) > run.position + 1: break
            if e is None and kind == 'box': return run.room()  # a box that never left the stack
            if e is None and not run.complete: raise Stop('enough')
            if e is None: raise Differs('makes %s %s, which the original does not' % (kind, self.type_name(t)))
            e.used = True
        a = e.result[0]
        run.fresh.add(a)
        if t and kind == 'new': run.data.kind[a] = t
        run.data.memory.setdefault((a, 0), None)
        for i in range(8): run.data.memory[a + i, 0] = (KLASS + a - HEAP) >> 8 * i & 255
        return a

    def plain(self, t): return t[:2] if t and t[0] == 'def' else t and t[0]

    def type_name(self, t):
        try: return self.l.names.type(t)
        except Exception: return str(t)

    def content(self, a, size, kind='u1'):
        """What a call sees behind an address."""
        return self.run.read(a, size, kind)

    def record(self, e, args, result):
        """First run: args are (value, bytes behind it, kind behind it)."""
        run = self.run
        for i, (v, size, kind) in enumerate(args):
            if not size and not v[1] and run.local(v[0]): size, kind = 64, 'u1'
            known = size and not v[1] and v[0] >= 0x10000
            e.args.append((v, size if known else 0, self.content(v[0], size, kind) if known else None, known and run.local(v[0]), self.content(v[0] + 0x10, 8, 'u8') if not v[1] and run.local(v[0]) else None))
        if not e.free: e.writes, run.writes = dict(run.writes), {}
        if result is not None:
            e.size = self.width(result)
            e.result = run.data.value(result), 0
        if not e.free:
            for i, (v, size, kind) in enumerate(args):
                if e.args[i][3] and (e.changes is None and run.data.guess or e.changes and i in e.changes):
                    bits = run.data.value(kind)
                    e.out[i] = size, bits
                    run.write(v[0], size, (bits, 0))
            run.forget()
        run.trace.append(e)
        if not e.free and run.fails is not None:
            if not run.fails:
                run.fails, e.thrown = None, True
                raise Thrown('planned', run.data.exception())
            run.fails -= 1
        return e.result

    def call(self, n):
        if self.l and n.v.empty and n.v.returns == 'void': return NOTHING
        if self.l: return self.follow(*self.l.target(n), n)
        fn, args, run_ = n.v, [], self.run
        if fn.name.endswith('InitializeArray') and len(n.a) > 1 and strip(n.a[1]).k == 'fieldref':
            blob, a = self.w.p.initial(int(strip(n.a[1]).v)), self.value(n.a[0])
            size = run_.data.length.get(a[0], 0) * run_.data.unit.get(a[0], 0)
            if blob and size and not a[1]:
                blob = blob[:size]
                self.run.write(a[0] + 0x20, len(blob), (int.from_bytes(blob, 'little'), 0))
                return NOTHING
        for i, x in enumerate(n.a):
            p = fn.params[i] if i < len(fn.params) else None
            if p == 'MethodInfo*' or x.k == 'method': continue
            v = self.value(x) if x.k != 'num' else (self.number(x, self.ckind(p) if p else None), 0)
            size, kind = 0, 'u8'
            if x.k in ('ref', 'addr') and x.a[0].k == 'cell':
                kind = self.kind(x.a[0])
                size = x.a[0].v.size
                if self.width(kind) != size: kind = ((), size)
            elif p and p.endswith('*') and p != 'void*':
                kind = self.ckind(p[:-1])
                t = self.w.tree(p)
                size = self.width(kind) if t and t[0] == 'ptr' else None
            args.append((v, size, kind))
        if args and not args[0][0][0] and not args[0][0][1] and fn.items and all(not self.w.m.methods[i[0]].flags & 0x10 for i in fn.items): raise Thrown('null')
        e = Event('call', {i[0] for i in fn.items}, fn.name)
        e.free, e.changes = fn.empty, self.changed(fn)
        return self.record(e, args, self.ckind(fn.returns) if fn.returns != 'void' else None)

    def changed(self, fn):
        """Which arguments point at something that the called method may change; None when that is not known."""
        if self.names is None or not fn.items: return None
        rows = []
        for item in fn.items[:40]:
            s = self.names.signature(*item)
            rows.append({i for i, p in enumerate(([(0, 'ref' if self.w.is_value(s.owner) and not self.w.primitive(s.owner) else '')] if not s.static else []) + list(s.params)) if p[1]})
        return rows[0] if all(r == rows[0] for r in rows) else None

    def returned(self, x, slot):
        """Kind of what a virtual method returns, as far as the C code says whose method it is."""
        t = self.w.tree(x.c) if x.c else None
        if not t or t[0] != 'def' or not self.about: return None
        try:
            i, args = self.about.virtual(t, slot)
            r = self.about.names.signature(i, args).returns
        except (Failure, TypeError, LookupError): return None
        return self.kind_of(r) if self.w.is_value(r) else None

    def indirect(self, n):
        run = self.run
        if self.l: raise Stop('call that was not recognised')
        args = [(self.value(x), x.a[0].v.size if x.k == 'ref' and x.a[0].k == 'cell' else 0, self.kind(x.a[0]) if x.k == 'ref' else 'u8') for x in (n.a if n.k != 'pcall' else n.a[1:])]
        if n.k == 'icall': key, kind = (n.v[0][1], n.v[1]), 'interface'
        elif n.k == 'vcall': key, kind = n.v, 'virtual'
        else:
            t = n.a[0]
            while t.k == 'cast': t = t.a[0]
            a = self.value(t)
            if a[1]: raise Stop('call from nowhere')
            if CODE <= a[0] < OWN:
                at = (a[0] - CODE) % STEP - self.w.vtable
                if at < 0 or at % 16: raise Stop('call of an unknown function')
                key, kind = at // 16, 'virtual'
                me = HEAP + (a[0] - CODE) // STEP * STEP
                first = next((i for i, x in enumerate(args) if x[0][0] == me), None)
                if first == 1:  # the result goes to a buffer
                    e = Event('virtual', key, 'virtual %s' % key)
                    buffer = args.pop(0)
                    kind = self.returned(n.a[2], key)
                    if kind: buffer = buffer[0], self.width(kind), kind
                    self.record(e, args, buffer[2])
                    run.write(buffer[0][0], buffer[1], e.result)
                    return buffer[0]
            elif t.k == 'load' and t.v[0] == 0x18:
                key, kind = None, 'delegate'
                y = bare(n.a[2]) if len(n.a) > 2 else None
                if y is not None and y.k == 'load' and self.value(y.a[0]) == self.value(t.a[0]) and bare(n.a[1]).k in ('ref', 'addr', 'cell'):  # the result goes to a buffer
                    x = bare(t.a[0])
                    x = next((v.type for v in [n.v.var for s in everything(self.about.body) for a in s.a for n in nodes(a) if n.k == 'cell' and n.v.var is not None] if v.store == x.v.store and v.type and self.w.is_delegate(v.type)), None) if x.k == 'cell' else None
                    d = self.w.definition(x)
                    if d is None: raise Stop('delegate of unknown type')
                    i = next(i for i in range(d.methodStart, d.methodStart + d.methodCount) if self.w.m.string(self.w.m.methods[i].name) == 'Invoke')
                    result = self.kind_of(self.about.names.signature(i, x[2]).returns)
                    buffer = args.pop(0)
                    args[0] = self.raw(t.a[0]), 0, 'u8'
                    e = Event(kind, key, 'delegate')
                    self.record(e, args, result)
                    run.write(buffer[0][0], self.width(result), e.result)
                    return buffer[0]
                args[0] = self.raw(t.a[0]), 0, 'u8'  # it gets the target of the delegate instead of the delegate
            else: raise Stop('call of an unknown function')
        e = Event(kind, key, '%s %s' % (kind, key))
        return self.record(e, args, self.answers(n, kind, key) or 'u8')

    def answers(self, n, kind, key):
        """Kind of what an interface or virtual method returns in a register: a 'bool' must be false and true in turn, not the end of an address."""
        if not self.about: return None
        if kind == 'interface':
            m = self.w.m
            i = next((i for i in range(m.types[key[0]].methodStart, m.types[key[0]].methodStart + m.types[key[0]].methodCount) if m.methods[i].slot == key[1]), None)
            if i is None: return None
            try: t = self.about.names.signature(i, n.v[0][2] if len(n.v[0]) > 2 else ()).returns
            except (Failure, TypeError, LookupError): return None
            r = self.kind_of(t) if t != ('prim', 1) and t[0] != 'var' and self.w.is_value(t) else None
        elif kind == 'virtual':
            me = next((x for x in (n.a[1:] if n.k == 'pcall' else n.a) if x.k not in ('ref', 'addr', 'num')), None)
            r = self.returned(me, key) if me is not None else None
        else: return None
        return r if r and self.width(r) <= 8 else None

    def follow(self, sig, args, n=None):
        run = self.run
        if sig.name == '.ctor' and sig.owner == ('prim', 28): return NOTHING
        types = ([(('ptr', sig.owner), 'ref') if self.w.is_value(sig.owner) else (sig.owner, '')] if not sig.static else []) + [(t, mode) for t, mode, _ in sig.params]
        given = []
        for x, (t, mode) in zip(args, types):
            if mode:
                y = bare(x)
                v = self.raw(y) if y.k == 'cell' else (self.address(y), 0) if y.k not in ('ref', 'addr', 'call', 'raw') else self.value(y)
                given.append((v, self.w.size(t[1]) if self.w.is_value(t[1]) else 8))
            else:
                y = bare(x)
                if y.k in ('ref', 'addr') and t[0] != 'ptr': x = y.a[0]
                given.append((self.as_kind(x, self.kind_of(t)), 0))
        if not sig.static and not given[0][0][0] and not given[0][0][1]: raise Thrown('null')
        e = self.expected(sig)
        if e and sig.name in ('Add', 'Clear') and e.kind == 'call' and e.args and self.is_list(sig) and not self.agree(e, given): e = None  # that is another list, and this Add became part of the original
        if e is None: return self.model(sig, given, types)
        e.used = True
        run.position = run.trace.index(e, run.position) + 1
        rows = e.args
        if len(rows) < len(given): raise Differs('%s has %d arguments instead of %d' % (sig.name, len(given), len(rows)))
        for i, ((v, size), (old, inside, content, local, boxed)) in enumerate(zip(given, rows)):
            t, mode = types[i]
            seen = t
            if mode and content and not local and i == 0 and not sig.static and run.local(v[0]): mode = ''  # C# calls the method on a copy
            if mode and local:
                if not run.local(v[0]) and (i or sig.static): raise Differs('argument %d of %s is not a local' % (i, sig.name))  # a method that is called on a struct where it stands, and not on a copy, sees the same
                size, seen = min(size, inside), t[1] if t[0] == 'ptr' else t
                x, y = content, self.content(v[0], size)
                if mode == 'out' or not i and sig.name == '.ctor' or run.memory.get(v[0]) is None: continue  # an 'out' argument
            elif mode: x, y, size = old, v, 8
            elif types[i][1]: x, y, size, seen = content, self.content(v[0], min(size, inside)), min(size, inside), t[1] if t[0] == 'ptr' else t
            else:
                size = self.width(self.kind_of(t))
                x, y = old if not content or self.w.is_reference(t) or t[0] == 'ptr' else content, v
                if content and size > inside: size = inside
            if boxed and not mode and self.w.is_reference(t):  # a box that never left the stack
                if v[1] or v[0] < 0x10000: raise Differs('argument %d of %s is not a box' % (i, sig.name))
                x, y, size = boxed, self.content(v[0] + 0x10, 8, 'u8'), 8
                x = x[0], x[1] | y[1]
                y = y[0], 0
            if CODE <= x[0] < OWN and sig.name == '.ctor' and i == 2 and not y[1] and self.virtual(x[0], y[0]): continue
            known = mask(size) & ~x[1] & self.used(seen, size)
            if x[0] & known != y[0] & known or y[1] & known: raise Differs('argument %d of %s is %s instead of %s' % (i, sig.name, '?' if y[1] & known else hex(y[0] & mask(size)), hex(x[0] & mask(size))))
        if not e.free:
            run.same_writes(e.writes, self.private)
            for i, (size, bits) in e.out.items():
                if i < len(given) and types[i][1]: run.write(given[i][0][0], min(size, given[i][1]), (bits, 0))
            run.forget()
        if e.thrown: raise Thrown('planned', run.data.exception())
        size = self.width(self.kind_of(sig.returns)) if sig.returns != ('prim', 1) else 0
        return e.result[0], mask(size) & ~mask(e.size) if size > e.size else 0

    def used(self, t, size):
        """The bits of a value that are in one of its fields."""
        kind = self.kind_of(t[1] if t[0] == 'ptr' and size > 8 else t)
        if isinstance(kind, str) or not kind[0]: return -1
        out = 0
        for o, k in kind[0]: out |= mask(SIZE.get(k, 8)) << 8 * o
        return out

    def virtual(self, a, b):
        """Is a the entry in an object's table for the method b?"""
        at = (a - CODE) % STEP - self.w.vtable - 8
        found = next((k[1][0] for k, v in self.run.data.tags.items() if v == b and k[0] == 'method'), None)
        return found is not None and at >= 0 and self.w.m.methods[found].slot == at // 16

    def expected(self, sig):
        """The next call of the original when it is this one."""
        run, x = self.run, self.w.m.methods[sig.index]
        empty = None
        for e in run.trace[run.position:]:
            if e.used or e.kind in ('new', 'box', 'array'): continue
            if e.kind == 'call' and (sig.index in e.key):
                if not e.free: return e
                empty = empty or e  # many methods share one empty function
            if e.kind == 'virtual' and x.flags & 0x40 and x.slot == e.key: return e
            if e.kind == 'interface' and x.declaring == e.key[0] and x.slot == e.key[1]: return e
            if e.kind == 'delegate' and sig.name == 'Invoke': return e
            if not e.free: return empty
        if not run.complete and not empty: raise Stop('enough')
        return empty

    def is_list(self, sig): return sig.owner[0] == 'def' and self.w.p.full_name(sig.owner[1]).split('<')[0] == 'System.Collections.Generic.List'

    def agree(self, e, given):
        for ((v, _), (old, _, content, _, _)) in zip(given, e.args):
            x = content or old
            if (x[0] ^ v[0]) & ~x[1] & ~v[1] & mask(4): return False
        return True

    def model(self, sig, given, types):
        """What the original does itself where the recovered code calls a method."""
        run, w = self.run, self.w
        full = w.p.full_name(sig.owner[1]).split('<')[0] if sig.owner[0] == 'def' else ''
        if full == 'System.Collections.Generic.List' and sig.name in ('Add', 'Clear'):
            at = {r[1]: r[0] for r in w.layout(sig.owner)}
            me = given[0][0][0]
            if me < 0x10000: raise Thrown('null')
            read = lambda f, k: run.read(me + at[f], SIZE[k], k)[0]
            run.write(me + at['_version'], 4, (read('_version', 'i4') + 1 & mask(4), 0))
            size = read('_size', 'i4')
            if sig.name == 'Add':
                items = read('_items', 'p')
                if items < 0x10000: raise Thrown('null')
                if size < run.read(items + 0x18, 4, 'i4')[0]:
                    k = self.kind_of(sig.params[0][0])
                    run.write(me + at['_size'], 4, (size + 1, 0))
                    run.write(items + 0x20 + signed(size, 4) * self.width(k), self.width(k), given[1][0])
                    return NOTHING
                name, extra = 'AddWithResize', given
            else:
                run.write(me + at['_size'], 4, (0, 0))
                if signed(size, 4) <= 0: return NOTHING
                for e in run.trace[run.position:]:
                    if e.kind == 'call' and re.search(r'(\$\$|__)Clear', e.name):
                        e.used = True
                        run.position = run.trace.index(e, run.position) + 1
                        run.same_writes(e.writes, self.private)
                        run.forget()
                        if e.thrown: raise Thrown('planned', run.data.exception())
                        return NOTHING
                    if not e.free: break
                return NOTHING
            for e in run.trace[run.position:]:
                if e.kind == 'call' and name in e.name:
                    e.used = True
                    run.position = run.trace.index(e, run.position) + 1
                    run.same_writes(e.writes, self.private)
                    run.forget()
                    if e.thrown: raise Thrown('planned', run.data.exception())
                    return NOTHING
                if not e.free: break
        if sig.name == 'IsValid' and full.startswith('UnityEngine.Rendering.RenderGraphModule.'):
            handle = ('def', w.by_name['UnityEngine.Rendering.RenderGraphModule.ResourceHandle`0'], ())
            at, statics = {r[1]: r[0] for r in w.layout(handle)}, {r[1]: r[0] for r in w.statics(handle)}
            x = run.read(given[0][0][0] + at['m_Value'], 4, 'u4')[0] & 0xFFFF0000
            base = run.data.tag(('statics', handle))
            return int(x != 0 and any(x == run.read(base + statics[s], 4, 'u4')[0] for s in ('s_CurrentValidBit', 's_SharedResourceValidBit'))), 0
        if sig.name == '.ctor': return self.enter(sig, [g[0] for g in given])
        e = next((e for e in run.trace[run.position:] if not e.used and not e.free), None)
        if e is None and self.idle(sig): return NOTHING
        raise Differs('calls %s where the original %s' % (sig.name, 'calls ' + e.name if e else 'does nothing more'))

    def idle(self, sig): return False

    def enter(self, sig, values):
        """The body of a constructor that was copied into the original."""
        c = self.w.constructors.get(sig.index) if self.w.constructors else None
        if c is None:
            if not sig.params: return NOTHING
            raise Stop('unknown constructor')
        inner = Machine(self.w, self.run, c.lift, c.lift.low)
        inner.private = self.private
        inner.enter_with(dict(zip([c.this, *c.params], values)))
        inner.block(c.body)
        return NOTHING

    def enter_with(self, values):
        for v in self.l.flow.vars:
            if v.param in values:
                self.home[v] = self.run.room()
                x = values[v.param]
                if v.type and self.w.is_value(v.type) and v.type[0] != 'ptr' and self.low.local.get(v.param, '').endswith('*'):
                    a = self.run.room()
                    self.run.write(a, self.w.size(v.type), x)
                    x = a, 0
                self.run.write(self.home[v], v.size, x)

    def construct(self, n):
        t, sig = n.v
        if self.w.is_value(t):
            a = self.run.room()
            k = self.kind_of(t)
            self.run.write(a, self.width(k), (0, 0))
            if sig: self.follow(sig, [N('raw', [], a), *n.a])
            return self.run.read(a, self.width(k), k)
        values = []
        args = [x if sig and mode or bare(x).k in ('ref', 'addr', 'num', 'null') else N('kept', [], (self.value(x), self.kind(x)), x.c) for x, (_, mode, _) in zip(n.a, sig.params if sig else [(None, '', None)] * len(n.a))]  # C# makes the object after it has the arguments
        a = self.allocate('new', t)
        if sig: self.follow(sig, [N('raw', [], a), *args])
        return a, 0

    # ---- statements -----------------------------------------------------------------------------
    def leave(self, s):
        if s.k == 'throw':
            v = self.value(s.a[0])
            raise Thrown('exception', v[0])
        raise Thrown({'fault': str(s.v)}.get(s.k, s.k), 0)

    def set(self, s):
        target, value = s.a
        size = target.v.size if target.k == 'cell' else target.v[2] if target.k == 'load' else 8
        run = self.run
        if self.l and target.k == 'cell' and target.v.var.type and target.v.var.type[0] == 'ptr' and target.v.var.param is None:
            y = bare(value)
            return run.write(self.store(target), 8, self.raw(y) if y.k == 'cell' else (self.address(y), 0) if y.k in ('load',) else self.value(y))
        if not self.l and size == 8 and target.c.endswith('*') and value.c and not value.c.endswith('*') and value.k in ('cell', 'load', 'call') and not isinstance(self.ckind(value.c), str):
            kind, a = self.ckind(value.c), run.room()  # a struct that was returned through memory, which is read before anything else goes there
            run.write(a, self.width(kind), self.value(value))
            return run.write(self.address(target), 8, (a, 0))
        if target.k == 'cell' and self.kept(target.v.var):
            kind, a = self.kind_of(target.v.var.type), run.room()
            run.write(a, self.width(kind), self.as_kind(value, kind))
            return run.write(self.store(target), 8, (a, 0))
        kind = self.kind(target)
        if self.width(kind) != size: kind = 'u%d' % size if size in (1, 2, 4, 8) else ((), size)
        if value.k in ('ref', 'addr') and self.l and size != 8: value = value.a[0]
        self.later = None
        a, later = run.read(self.store(target), 8, 'p')[0] if self.holds(target) else self.address(target, True), self.later
        v = self.as_kind(value, kind)  # C# looks at the address after it has the value
        if a < 0x10000: raise Thrown('null')
        if later: self.inside(*later)
        run.write(a, size, v, kind)
        if self.l and target.k == 'load' and not run.local(a): self.note(target, a)

    def note(self, n, a):
        """Remembers which bytes around a field belong to no field."""
        try: _, steps, _ = self.l.place(n)
        except Failure: return
        if not steps or steps[-1][0] != 'f' or not steps[-1][2] or steps[-1][2][0] != 'def': return
        t, rows = steps[-1][2], self.w.layout(steps[-1][2])
        at = next((r[0] for r in rows if r[1] == steps[-1][1]), None)
        if at is None: return
        if t not in self.w.gaps:
            full = {o + i for r in rows for o, k in ([(r[0] + q[0], q[1]) for q in self.w.leaves(r[2])] if self.w.is_value(r[2]) else [(r[0], 8)]) for i in range(k)}
            self.w.gaps[t] = [i for i in range(min(full, default=0), (max(full, default=0) + 8) & -8) if i not in full]
        self.run.gaps.update(a - at + i for i in self.w.gaps[t])

    def has(self, s, label): return any(x.k == 'label' and x.v == label or self.has(x, label) for b in lists(s) for x in b)

    def block(self, statements, enter=None):
        i = 0
        if enter is not None:
            i = next(i for i, s in enumerate(statements) if s.k == 'label' and s.v == enter or self.has(s, enter))
        while i < len(statements):
            s = statements[i]
            into, enter = enter if enter is not None and s.k != 'label' else None, None
            r = self.statement(s, into)
            i += 1
            if r is not None and r[0] == 'goto':
                at = next((k for k, x in enumerate(statements) if x.k == 'label' and x.v == r[1] or self.has(x, r[1])), None)
                if at is None: return r
                i, enter = at, r[1]
                continue
            if r is not None: return r
        return None

    def statement(self, s, enter=None):
        k, run = s.k, self.run
        run.left -= 1
        if run.left < 0: raise Stop('enough')
        if k == 'set': self.set(s)
        elif k == 'do': self.value(s.a[0])
        elif k == 'if':
            if enter is not None: return self.block(s.v[0] if any(x.k == 'label' and x.v == enter or self.has(x, enter) for x in s.v[0]) else s.v[1], enter)
            return self.block(s.v[0] if self.truth(s.a[0]) else s.v[1])
        elif k in ('while', 'dowhile', 'for'):
            step, body = s.v if k == 'for' else ((), s.v)
            if k == 'for' and hasattr(s.c, 'k') and enter is None: self.set(s.c)
            first = k == 'dowhile' or enter is not None
            while first or self.truth(s.a[0]):
                first = False
                run.left -= 1
                if run.left < 0: raise Stop('enough')
                r, enter = self.block(body, enter), None
                if r is not None and r[0] == 'break': break
                if r is not None and r[0] != 'continue': return r
                for x in step: self.statement(x)
        elif k == 'switch':
            if enter is not None: at = next(i for i, x in enumerate(s.v) if x.k == 'label' and x.v == enter or self.has(x, enter))
            else:
                kind = self.kind(s.a[0])
                v = self.value(s.a[0])
                if v[1] & mask(self.width(kind)): raise Stop('decision from nowhere')
                at = next((i for i, x in enumerate(s.v) if x.k == 'case' and self.number(strip(x.a[0]), kind) == v[0] & mask(self.width(kind))), None)
                if at is None: at = next((i for i, x in enumerate(s.v) if x.k == 'default'), None)
            if at is not None:
                r = self.block(s.v[at:], enter)
                if r is not None and r[0] != 'break': return r
        elif k == 'try' and s.c == 'finally':
            inside = enter if enter is not None and any(x.k == 'label' and x.v == enter or self.has(x, enter) for x in s.v[0]) else None
            try: r = self.block(s.v[0], inside)
            except Thrown:
                self.block(s.v[1])
                raise
            return self.block(s.v[1]) or r
        elif k == 'try':
            try: r = self.block(s.v[0], enter if enter is not None and any(x.k == 'label' and x.v == enter or self.has(x, enter) for x in s.v[0]) else None)
            except Thrown as e:
                self.catching.append(e.args[1] if len(e.args) > 1 and e.args[1] else run.data.exception())
                r = self.block(s.v[1])
                self.catching.pop()
            return r
        elif k == 'return':
            if not s.a: return 'return', None
            kind = self.wants or self.kind(s.a[0])
            return 'return', ((self.as_kind(s.a[0], kind) if self.wants else self.value(s.a[0])), self.width(kind))
        elif k in ('break', 'continue'): return (k,)
        elif k == 'goto': return 'goto', s.v
        elif k in ('throw', 'rethrow', 'fault', 'badcast'): self.leave(s)
        elif k == 'block': return self.block(s.v, enter)
        elif k == 'chain': self.follow(s.v, s.a)
        elif k == 'foreach': return self.each(s)
        elif k not in ('label', 'case', 'default'): raise Stop('statement ' + k)


    def each(self, s):
        enter, test, current, after = s.was
        self.statement(enter)
        while self.truth(test):
            self.run.left -= 1
            if self.run.left < 0: raise Stop('enough')
            try:
                if current is not None: self.set(N('set', [s.c, current], None, s.c.c))
                r = self.block(s.v)
            except Thrown:
                if self.l.marked: self.block(after)
                raise
            if r is not None and r[0] == 'break': break
            if r is not None and r[0] != 'continue':
                self.block(after)
                return r
        self.block(after)


def strip(n):
    while n.k in ('cast', 'typed'): n = n.a[0]
    return n


def original(world, data, lift, fails=None):
    """Runs the decompiled form. Returns (trace, result, exception, writes, private memory)."""
    shown = getattr(lift, 'plain', None) if data.raw else None
    low, run = shown.low if shown else lift.low, Run(data)
    run.fails = fails
    m = Machine(world, run, None, low)
    m.names, m.about = lift.names, lift
    values, private = {}, []
    for n in low.params:
        if n == '__return_storage_ptr__': continue
        c = low.local[n]
        t = lift.param.get(n, (None, '', ''))
        kind = m.ckind(c)
        if c == 'MethodInfo*': v = data.tag('method')
        elif c.endswith('*'):
            v = data.object() if t[1] == 'this' or t[2] or t[0] and world.is_value(t[0]) else data.number('p')
            if t[0] and (t[2] not in ('', 'this') or world.is_value(t[0])): v += 0x100  # not the start of an object
            if t[0] and world.is_value(t[0]) and t[0][0] != 'ptr' and not t[2]:
                private.append(v)
                data.still.add(v - v % STEP)
        else: v = data.value(kind)
        values[n] = v, 0
        a = run.room()
        m.home[n] = a
        run.write(a, m.width(kind), (v, 0))
    result, error = None, None
    try:
        r = m.block(shown.start if shown else lift.start)
        if r is not None and r[0] == 'return': result = r[1]
    except Thrown as e: error = e.args[0]
    except Stop as e:
        if e.args[0] != 'enough' or not run.trace: raise
        run.complete = False
    return run, result, error, values, private


def compare(world, lift, seed):
    """'same', or raises Differs, or Stop when nothing can be said."""
    if getattr(lift, 'lost', None): raise Differs('loses a call: %s' % (lift.lost,))  # the tree that is compared starts after that
    def either(raw):
        try: return attempt(world, lift, seed, True, raw)
        except (Differs, Stop) as e:
            try: return attempt(world, lift, seed, False, raw)
            except (Differs, Stop): raise e
    result = either(False)
    if getattr(lift, 'plain', None):
        try: either(True)
        except Differs as e: raise Differs('before cleaning: ' + str(e))
        except Stop: pass
    return result


def special(lift):
    """The numbers in the cases of all switch statements and in comparisons, so that every branch is tried."""
    if not hasattr(lift, 'special'):
        out = set()

        def look(n, asked):
            if n.k == 'num' and asked and isinstance(n.v, int): out.add(n.v)
            for a in n.a:
                if isinstance(a, N): look(a, asked and n.k in ('cast', 'typed') or n.k == 'case' or n.k == 'bin' and n.v in ('==', '!=', '<', '<=', '>', '>='))
        for s in everything(lift.start):
            if s.k == 'case' or s.a: look(s, False)
        lift.special = tuple(sorted(out)) if len(out) < 200 else ()
    return lift.special


def attempt(world, lift, seed, guess, raw=False):
    data = Data(world, seed)
    data.raw = raw
    data.guess, data.special = guess, special(lift) if seed % 3 else ()
    first, result, error, values, private = original(world, data, lift)
    calls = sum(not e.free for e in first.trace)
    if seed % 2 and calls and any(s.k == 'try' for s in everything(lift.start)):  # one of the calls fails
        data = Data(world, seed)
        data.raw = raw
        data.guess, data.special = guess, special(lift) if seed % 3 else ()
        first, result, error, values, private = original(world, data, lift, seed * 7919 % calls)
    run = Run(data, first.trace)
    run.complete = first.complete
    m = Machine(world, run, lift, lift.low)
    m.private = private
    for v in lift.flow.vars:
        if v.param in values:
            m.home[v] = run.room()
            run.write(m.home[v], 8, values[v.param])
        elif getattr(v, 'zeroed', False):
            m.home[v] = run.room()
            run.write(m.home[v], v.size, (0, 0))
    raised, got = None, None
    try:
        m.wants = None if lift.sig.ref or lift.sig.returns == ('prim', 1) else m.kind_of(lift.sig.returns)
        r = m.block(lift.body)
        if r is not None and r[0] == 'return': got = r[1]
    except Thrown as e: raised = e.args[0]
    if not first.complete: return 'same so far'
    if raised == 'null' and not error:  # the original called a method on nothing, which throws as well
        e = next((e for e in first.trace[run.position:] if not e.used and not e.free), None)
        if e and e.args and e.args[0][0] == NOTHING: return 'same'
    if error or raised:
        if bool(error) != bool(raised): raise Differs('throws %s instead of %s' % (raised, error))
        if error != 'planned' or raised != 'planned': return 'same'
    left = next((e for e in first.trace[run.position:] if not e.used and not e.free), None)
    if left: raise Differs('does not call ' + left.name)
    run.same_writes(first.writes, private)
    if lift.sig.returns != ('prim', 1) and result and not error:
        (a, b), have = got or (NOTHING, 0)
        size = min(result[1], have)
        known = mask(size) & ~result[0][1] & m.used(lift.sig.returns, size)
        if a & known != result[0][0] & known or b & known: raise Differs('returns %s instead of %s' % ('?' if b & known else hex(a & mask(size)), hex(result[0][0] & mask(size))))
    return 'same'


def show(world, lift, seed):
    """Prints the trace of one run, for looking into a difference."""
    data = Data(world, seed)
    try: run, result, error, values, private = original(world, data, lift)
    except Stop as e: print('stop', e); return
    text = lambda v: ('?' if v[1] else '') + run.name(v[0])
    for k, v in values.items(): print('   ', k, '=', text(v))
    for e in run.trace:
        for a, b in sorted(e.writes.items()): print('      %s = %02X' % (run.name(a), b & 255))
        print('   ', e.kind, e.name, *[text(a[0]) + (' [%x]' % a[2][0] if a[2] else '') for a in e.args], '->', text(e.result), {k: hex(v[1]) for k, v in e.out.items()} or '', '(free)' if e.free else '')
    for a, b in sorted(run.writes.items()): print('      %s = %02X' % (run.name(a), b & 255))
    print('    result', result and text(result[0]), 'throws', error)
