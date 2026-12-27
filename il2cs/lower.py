"""Turns cleaned C trees into operations on places: local storage by byte range, or memory reached from an object with an offset."""
import ast
import re
from .world import Function, THREAD

STACK = re.compile(r'_*[A-Za-z]*Stack(X?)Y?(_?)([0-9a-f]+)$|in_stack_([0-9a-f]+)$|local_([0-9a-f]+)$')
PACKED = re.compile(r'_(\d+)_(\d+)_$')
SMALL = (1, 2, 4, 8)
COMPARE = {'==', '!=', '<', '>', '<=', '>='}
FRAME = '<frame>'
STACK_POINTER = ('id', 'register0x00000020')
REAL, SIGNED = {4: 'float', 8: 'double'}, {1: 'sbyte', 2: 'short', 4: 'int', 8: 'longlong'}
WHOLE_C = {'int', 'uint', 'longlong', 'ulonglong', 'short', 'ushort', 'sbyte', 'byte', 'char', 'long', 'ulong'}
NUMERIC = WHOLE_C | {'float', 'double'}


class Unsupported(Exception):
    def __init__(self, text, detail=''):
        super().__init__(text)
        self.detail = detail


class N:
    """k kind, a children, v detail, c C type."""
    __slots__ = ('k', 'a', 'v', 'c', 'was')

    def __init__(self, k, a=(), v=None, c=''): self.k, self.a, self.v, self.c, self.was = k, list(a), v, c, None

    def __repr__(self): return '%s%s%s' % (self.k, '' if self.v is None else '<%s>' % (self.v,), '(%s)' % ', '.join(map(repr, self.a)) if self.a else '')


class Access:
    """One use or definition of a byte range of local storage."""
    __slots__ = ('store', 'lo', 'size', 'agg', 'use', 'define', 'var', 'c', 'guess', 'options')

    def __init__(self, store, lo, size, agg, use, define, c): self.store, self.lo, self.size, self.agg, self.use, self.define, self.var, self.c, self.guess, self.options = store, lo, size, agg, use, define, None, c, None, None

    def __repr__(self): return self.var.name if self.var is not None and getattr(self.var, 'name', None) else '%s[%d:%d]' % (self.store, self.lo, self.lo + self.size)


def strip(e):
    while e[0] == 'cast': e = e[2]
    return e


class Lower:
    def __init__(self, world, parsed, names=None):
        self.w, self.names = world, names
        self.name, self.returns, params, local, self.body = parsed
        self.local, self.arrays = {}, set()
        for t, n in params: self.local[n] = t
        for t, n, count in local:
            self.local[n] = t
            if count or '[' in t: self.arrays.add(n)
        self.params = [n for _, n in params]
        self.only_buffers, self.temps, self.open = None, 0, []
        self.hidden = bool(params) and params[0][1] == '__return_storage_ptr__'
        self.stray, self.found = {}, set()
        if any(x == STACK_POINTER for x in self.everything()): self.offsets()
        self.strays({n: (t, count) for t, n, count in local if count})

    def everything(self):
        from .clean import walk
        return walk(self.body)

    def offsets(self):
        """Places on the stack that are only given as a distance from the stack pointer."""
        from .clean import rewrite
        def named(t):
            if t[0] == 'bin' and t[1] in ('+', '-') and strip(t[2]) == STACK_POINTER:
                n = strip(t[3])
                sign = -1 if t[1] == '-' else 1
                if n[0] == 'un' and n[1] == '-': n, sign = strip(n[2]), -sign
                if n[0] == 'num': return ('un', '&', ('id', 'stack0x%016x' % (sign * int(n[1].rstrip('uUlL'), 0) & (1 << 64) - 1)))
            if t[0] == 'call' and t[1] == ('id', 'SUB81') and t[2][1] == ('num', '0') and strip(t[2][0])[0] == 'un' and strip(t[2][0])[1] == '&' and strip(t[2][0])[2][1].startswith('stack0x'): return t[2][0]
            return t
        self.body = rewrite(self.body, named)
        for x in self.everything():
            if x[0] == 'id' and re.match('stack0x[0-9a-f]{16}$', x[1]): self.found.add(x[1])

    def strays(self, counted):
        """Places on the stack without a declaration: '_x' is what starts at x but is wider, 'stack0xff…' a bare offset. What they are copied to or from tells their size."""
        from .clean import walk
        body = self.body
        def stray(e): return e[0] == 'id' and e[1] not in self.local and re.match(r'_\w*Stack|stack0x', e[1])
        found = {x[1]: None for x in walk(body) if stray(x)}
        if not found: return
        for n in found:
            m = re.match(r'stack0x([0-9a-f]+)$', n)
            at = int(m[1], 16) if m else None
            self.stray[n] = self.storage(n.lstrip('_')) if not m else (FRAME, at - (1 << 64) if at >> 63 else at if at < 0x28 else 0x10000 + at)
        for _ in range(3):
            for x in walk(body):
                if x[0] != 'assign' or x[1] != '=': continue
                for a, b in ((x[2], x[3]), (x[3], x[2])):
                    a = strip(a)
                    if stray(a) and found[a[1]] is None and not stray(strip(b)):
                        try: c = self.ctype(b)
                        except Unsupported: continue
                        if strip(b)[0] == 'id' and strip(b)[1] in counted: c = '%s[%d]' % counted[strip(b)[1]] if '[' not in c else c
                        if c: found[a[1]] = c
            for n, c in list(found.items()):
                if c: self.local[n] = c; del found[n]
        for n in found:
            if n in self.found: self.local[n] = 'undefined'
            if n.lstrip('_') in counted: self.local[n] = '%s[%d]' % counted[n.lstrip('_')]

    # ---- C types --------------------------------------------------------------------------------
    def ctype(self, e):
        k = e[0]
        if k == 'id':
            n = e[1]
            if n in self.local: return self.local[n] + ('*' if n in self.arrays else '')
            if n in ('true', 'false'): return 'bool'
            if n in self.w.global_type: return self.w.global_type[n]
            if n in self.w.enum_value: return self.w.enum_value[n][0]
            return 'undefined8'
        if k == 'num': return 'float' if '.' in e[1] and 'x' not in e[1] else 'longlong' if len(e[1]) > 10 else 'int'
        if k == 'str': return 'char*'
        if k == 'chr': return 'wchar16' if e[1][0] in 'uUL' else 'char'
        if k == 'call':
            f = e[1]
            if f[0] == 'id':
                n = f[1]
                if n in self.w.functions:
                    r = self.w.functions[n].returns
                    return r + '*' if self.big(r) else r
                if n in self.w.helpers: return self.w.helpers[n]
                if n.startswith('il2cpp_to_'): return n[10:]
                m = re.match(r'(SUB|CONCAT|ZEXT|SEXT)(\d)(\d)$|CONCAT(\d+)$|(SUB|ZEXT|SEXT)(\d{3,4})$', n)
                if m and m[1]: return {4: 'undefined4', 8: 'undefined8', 1: 'undefined1', 2: 'undefined2'}.get(int(m[2]) + int(m[3]) if m[1] == 'CONCAT' else int(m[3]), 'undefined8')
                if n in ('ABS', 'SQRT', 'FLOOR', 'CEIL', 'ROUND', 'TRUNC'): return self.ctype(e[2][0])
                if n == 'NAN' or n.startswith(('SBORROW', 'CARRY', 'SCARRY')): return 'bool'
            return 'undefined8'
        if k == 'index': return self.pointee(self.ctype(e[1]))
        if k in ('dot', 'arrow'):
            base = self.ctype(e[1])
            return self.field(self.pointee(base) if k == 'arrow' else base, e[2])[1]
        if k == 'cast': return e[1]
        if k == 'un':
            if e[1] == '*': return self.pointee(self.ctype(e[2]))
            if e[1] == '&': return self.ctype(e[2]) + '*'
            return 'bool' if e[1] == '!' else self.ctype(e[2])
        if k == 'post': return self.ctype(e[2])
        if k == 'bin':
            if e[1] in COMPARE or e[1] in ('&&', '||'): return 'bool'
            a, b = self.ctype(e[2]), self.ctype(e[3])
            if a.endswith(']'): a = self.pointee(a) + '*'
            if b.endswith(']'): b = self.pointee(b) + '*'
            if a.endswith('*'): return a if not b.endswith('*') else 'longlong'
            if b.endswith('*'): return b
            if 'double' in (a, b): return 'double'
            if 'float' in (a, b): return 'float'
            if e[1] in ('<<', '>>'): return a
            return a if self.w.csize(a) >= self.w.csize(b) and e[2][0] != 'num' else b
        if k == 'cond': return self.ctype(e[2])
        if k == 'assign': return self.ctype(e[2])
        if k == 'comma': return self.ctype(e[1][-1])
        raise Unsupported('expression ' + k)

    def pointee(self, c):
        if c.endswith('*'): return c[:-1]
        if c.endswith(']'): return c[:c.index('[')]
        return 'undefined'

    def field(self, c, name):
        m = PACKED.match(name)
        if m: return int(m[1]), {1: 'undefined1', 2: 'undefined2', 4: 'undefined4', 8: 'undefined8'}.get(int(m[2]), 'undefined1[%s]' % m[2])
        if name.startswith('field_0x'): return int(name[8:].split('_')[0], 16), 'undefined'
        s = self.w.structs.get(c)
        if not s or name not in s[1]: raise Unsupported('field %s of %s' % (name, c))
        return s[1][name]

    def big(self, c): return self.w.is_struct(c) and self.w.csize(c) not in SMALL

    # ---- places ---------------------------------------------------------------------------------
    def storage(self, name):
        if name == '__return_storage_ptr__' and self.hidden: raise Unsupported('return buffer used as a value')
        if name in self.stray: return self.stray[name]
        m = STACK.match(name)
        if not m: return name, 0
        if name.startswith('_') : raise Unsupported('overlapping stack name')
        if m[4]: return FRAME, 0x10000 + int(m[4], 16) if len(m[4]) < 16 else int(m[4], 16) - (1 << 64)
        if m[5]: return FRAME, -int(m[5], 16)
        return FRAME, int(m[3], 16) + (0 if m[1] else 0x10000) if m[1] or not m[2] else -int(m[3], 16)

    def lv(self, e):
        """(base, offset, [(index, scale)]) of a place."""
        k = e[0]
        if k == 'id':
            if e[1] in self.local:
                store, at = self.storage(e[1])
                return store, at, []
            return self.lower(e), 0, []
        if k == 'dot':
            b, o, i = self.lv(e[1])
            return b, o + self.field(self.ctype(e[1]), e[2])[0], i
        if k == 'arrow':
            b, o, i = self.pt(e[1])
            return b, o + self.field(self.pointee(self.ctype(e[1])), e[2])[0], i
        if k == 'index':
            c = self.ctype(e[1])
            b, o, i = self.pt(e[1])
            return self.shift(b, o, i, e[2], self.w.csize(self.pointee(c)))
        if k == 'un' and e[1] == '*': return self.pt(e[2])
        if k == 'cast': return self.lv(e[2])
        if k == 'call' or k == 'assign' or k == 'comma': return self.lower(e), 0, []
        raise Unsupported('place ' + k)

    def shift(self, b, o, i, index, scale):
        """Adds index * scale to an address."""
        x = strip(index)
        if x[0] == 'num': return b, o + int(x[1].rstrip('uUlL'), 0) * scale, i
        if x[0] == 'un' and x[1] == '-' and x[2][0] == 'num': return b, o - int(x[2][1].rstrip('uUlL'), 0) * scale, i
        if x[0] == 'bin' and x[1] == '*' and strip(x[3])[0] == 'num': return self.shift(b, o, i, x[2], scale * int(strip(x[3])[1].rstrip('uUlL'), 0))
        if x[0] == 'bin' and x[1] in '+-' and strip(x[3])[0] == 'num':
            n = int(strip(x[3])[1].rstrip('uUlL'), 0) * scale
            return self.shift(b, o + (n if x[1] == '+' else -n), i, x[2], scale)
        if x[0] == 'bin' and x[1] == '+' and scale == 1 and any(strip(y)[0] == 'bin' and strip(y)[1] == '*' for y in x[2:]):
            b, o, i = self.shift(b, o, i, x[2], scale)
            return self.shift(b, o, i, x[3], scale)
        return b, o, i + [(self.lower(x), scale)]

    def pointer_like(self, e):
        c = self.ctype(e)
        if c.endswith('*') or c.endswith(']'): return 3
        x = strip(e)
        if x[0] == 'num': return -1
        if self.ctype(x).endswith('*'): return 3
        if x[0] == 'bin' and x[1] == '+': return max(self.pointer_like(x[2]), self.pointer_like(x[3]))
        if x[0] == 'bin': return 0
        return 2 if self.w.csize(c) == 8 and x[0] in ('id', 'un', 'call', 'arrow', 'dot') and e[0] != 'cast' else 1

    def pt(self, e):
        """Same for a pointer value."""
        k = e[0]
        if k == 'cast': return self.pt(e[2])
        if k == 'un' and e[1] == '&': return self.lv(e[2])
        if k == 'id':
            if e[1] in self.arrays:
                store, at = self.storage(e[1])
                return store, at, []
            if e[1] == '__return_storage_ptr__' and self.hidden: return '<return>', 0, []
        if k in ('dot', 'arrow') and self.ctype(e).endswith(']'): return self.lv(e)
        if k == 'bin' and e[1] in '+-':
            l, r = e[2], e[3]
            if e[1] == '+' and self.pointer_like(r) > self.pointer_like(l): l, r = r, l
            c = self.ctype(l)
            scale = self.w.csize(self.pointee(c)) if c[-1:] in ('*', ']') else 1
            b, o, i = self.pt(l)
            if e[1] == '-':
                x = strip(r)
                if x[0] != 'num': raise Unsupported('pointer difference')
                return b, o - int(x[1].rstrip('uUlL'), 0) * scale, i
            return self.shift(b, o, i, r, scale)
        return self.lower(e), 0, []

    def place(self, spot, size, c, use=True, define=False):
        b, o, i = spot
        if isinstance(b, str):
            if i: raise Unsupported('indexed local storage')
            return N('cell', [], Access(b, o, size, self.w.types[c] if self.w.is_struct(c) else None, use, define, c), c)
        if b.k == 'addr' and b.a[0].k == 'load':
            x = b.a[0]
            return N('load', x.a + [n for n, _ in i], (x.v[0] + o, x.v[1] + tuple(s for _, s in i), size), c)
        if b.k == 'class' and o == 0xB8 and not i: return N('statics', [], b.v, c)
        return N('load', [b] + [n for n, _ in i], (o, tuple(s for _, s in i), size), c)

    def read(self, e, c=None):
        c = c or self.ctype(e)
        return self.place(self.lv(e), self.w.csize(c), c)

    # ---- expressions ----------------------------------------------------------------------------
    def lower(self, e):
        k = e[0]
        if k == 'id' and e[1] == '__return_storage_ptr__' and self.hidden: return N('ref', [self.deref(e, self.returns[:-1], True, True)], None, self.returns)
        if k == 'id': return self.identifier(e[1])
        if k == 'num':
            s = e[1]
            if 'x' not in s and ('.' in s or 'e' in s): return N('num', [], float(s.rstrip('fF')), 'real')
            return N('num', [], int(s.rstrip('uUlL'), 0), 'int')
        if k == 'chr':
            s = e[1].lstrip('uUL')
            return N('num', [], ord(ast.literal_eval(s if len(s) > 2 else repr(s[1:-1]))), self.ctype(e))
        if k == 'str': raise Unsupported('C text')
        if k in ('dot', 'arrow', 'index') or k == 'un' and e[1] == '*':
            c = self.ctype(e)
            if c.endswith(']') and k in ('dot', 'arrow') and PACKED.match(e[2]): return self.place(self.lv(e), self.w.csize(c), c)  # some bytes of a value, not an array
            if c.endswith(']') and k in ('dot', 'arrow'): return N('addr', [self.place(self.lv(e), self.w.csize(self.pointee(c)), self.pointee(c))], None, self.pointee(c) + '*')
            return self.read(e, c)
        if k == 'un':
            if e[1] == '&':
                c = self.ctype(e[2])
                spot = self.lv(e[2])
                if isinstance(spot[0], N) and spot[0].k in ('class', 'method', 'text') and not spot[1]: raise Unsupported('address of runtime data')
                return N('addr', [self.place(spot, self.w.csize(c), c, True, True)], None, c + '*')
            x = self.lower(e[2])
            if e[1] == '-' and x.k == 'num': return N('num', [], -x.v, x.c)
            if e[1] == '+': return x
            return N('un', [x], e[1], self.ctype(e))
        if k == 'cast': return self.cast(e)
        if k == 'bin':
            c = self.ctype(e)
            if c.endswith('*') and e[1] in '+-': return N('addr', [self.place(self.pt(e), self.w.csize(self.pointee(c)), self.pointee(c))], None, c)
            if e[1] in '+-' and max(self.pointer_like(e[2]), self.pointer_like(e[3])) == 3 and e[1] == '+': return N('addr', [self.place(self.pt(e), 1, 'undefined')], None, 'undefined*')
            return self.operation(self.lower(e[2]), self.lower(e[3]), e[1], c)
        if k == 'cond': return N('cond', [self.lower(x) for x in e[1:4]], None, self.ctype(e))
        if k == 'assign': return self.assign(e, True)
        if k == 'post': return N('setx', [self.target(e[2]), N('bin', [self.lower(e[2]), N('num', [], 1, 'int')], e[1][0], self.ctype(e[2]))], 'post', self.ctype(e))
        if k == 'comma': return N('comma', [self.lower(x) for x in e[1]], None, self.ctype(e))
        if k == 'call': return self.call(e)
        raise Unsupported(k)

    def identifier(self, n):
        if n in ('true', 'false'): return N('num', [], n == 'true', 'bool')
        if n in self.arrays:
            c = self.local[n]
            return N('addr', [self.place(self.lv(('id', n)), self.w.csize(self.pointee(c + '*')), c, True, True)], None, c + '*')
        if n in self.local: return self.read(('id', n))
        g = self.w.globals.get(n)
        if g:
            kind, v = g
            c = self.w.global_type[n]
            from .world import retree
            if kind == 'type': return N('class', [], self.w.plain(retree(v)), c)
            if kind == 'typeref': return N('typeref', [], self.w.plain(retree(v)), c)
            if kind == 'literal': return N('text', [], v, c)
            if kind in ('method', 'methodspec'): return N('method', [], (v[0], tuple(map(retree, v[1])), tuple(map(retree, v[2]))), c)
            return N('fieldref', [], v, c)
        if n in self.w.enum_value:
            c, v = self.w.enum_value[n]
            return N('num', [], v, c)
        if n in self.w.functions: return N('code', [], self.w.functions[n], 'code*')
        m = re.match(r'(?:[a-z]*Ram0*|_*DAT_)([0-9a-f]+)$', n)
        if m and int(m[1], 16) in self.w.builtin: return N('class', [], self.w.builtin[int(m[1], 16)], 'Il2CppClass*')
        if re.match(r'[a-z]Ram0|DAT_', n): return N('num', [], 1, 'char')  # an initialisation flag, long since set
        if n in ('INFINITY', 'NAN'): return N('num', [], float('inf' if n == 'INFINITY' else 'nan'), 'real')
        raise Unsupported('unnamed data ' + re.sub(r'[0-9a-f]{6,}', '', n))

    def cast(self, e):
        to, x = e[1], e[2]
        if to.endswith('*'):
            s = strip(x)
            if s[0] == 'num' and int(s[1].rstrip('uUlL'), 0) == 0: return N('null', [], None, to)
            y = self.lower(x)
            return N(y.k, y.a, y.v, to) if y.k in ('addr',) else N('cast', [y], None, to)
        c = self.ctype(x)
        y = self.lower(x)
        if to == c: return y
        if '[' in to: return y
        if y.k == 'zero' and self.w.is_struct(to): return N('zero', [], self.w.csize(to), to)
        return N('cast', [y], None, to)

    def target(self, e, c=None):
        c = c or self.ctype(e)
        if e[0] == 'id' and e[1] not in self.local: raise Unsupported('store to a global ' + e[1])
        return self.place(self.lv(e), self.w.csize(c), c, False, True)

    def assign(self, e, inside=False):
        op, l, r = e[1:]
        c = self.ctype(l)
        if op != '=': value = self.operation(self.lower(l), self.lower(r), op[:-1], c)
        elif c.endswith(']') and strip(r)[0] == 'id' and strip(r)[1] in self.arrays: value = self.place(self.lv(strip(r)), self.w.csize(c), c)
        else: value = self.lower(r)
        return N('setx' if inside else 'set', [self.target(l), value], None, c)

    # ---- calls ----------------------------------------------------------------------------------
    def deref(self, e, c, use=True, define=False): return self.place(self.pt(e), self.w.csize(c), c, use, define)

    def operation(self, a, b, op, c):
        n = N('bin', [a, b], op, c)
        if op in ('<', '>', '<=', '>=', '/', '%', '>>'): n.was = self.unsigned(n)  # the operands may get other types later
        return n

    def unsigned(self, n):
        """Does C do this operation without signs?"""
        ranks = [(self.w.csize(x.c), (x.c.startswith(('u', 'byte')) or x.c in self.w.unsigned_enums) and not x.c.endswith('*')) for x in n.a[:1 if n.v in ('<<', '>>') else 2] if x.k != 'num']
        size = max([s for s, _ in ranks] + [4])
        return any(u and s == size for s, u in ranks)

    def argument(self, e, p):
        if p and self.big(p): return self.deref(e, p)
        x = strip(e)
        if x == ('id', '__return_storage_ptr__') and self.hidden: return N('ref', [self.deref(x, self.returns[:-1], True, True)], None, self.returns)
        if x[0] == 'num' and (p or self.ctype(e)).endswith('*'): return N('null', [], None, p)
        if p == 'MethodInfo*': return self.lower(x) if x[0] == 'id' and x[1] in self.w.globals else N('null', [], None, p)
        if p and p.endswith('*') and p != 'void*':
            q = self.pointee(p)
            if q.endswith('*') or q in self.w.enums or self.w.is_struct(q) or q in ('bool', 'byte', 'sbyte', 'short', 'ushort', 'int', 'uint', 'float', 'double', 'longlong', 'ulonglong', 'wchar16'):
                return N('ref', [self.deref(e, q, True, True)], None, p)
        if p == 'void*' or p is None or p == 'undefined8':
            c = self.ctype(e if e[0] != 'cast' or x[0] == 'num' else x)
            local = x[0] == 'un' and x[1] == '&' or x[0] == 'id' and x[1] in self.arrays
            if local: return N('ref', [self.deref(e, self.pointee(self.ctype(x)), True, True)], None, c)
        return self.lower(e)

    def call(self, e):
        f, args = e[1], e[2]
        if f[0] == 'id':
            n = f[1]
            if n in self.w.functions:
                first = strip(args[0]) if len(args) > 1 else ('',)
                if first[0] == 'id' and self.w.globals.get(first[1], ('',))[0] in ('method', 'methodspec') and any(x[0] == self.lower(first).v[0] for x in self.w.functions[n].items): args = args[1:] + args[:1]  # generic methods of interfaces are called as f(method, object, arguments)
                return self.named(self.exact(self.w.functions[n], args), args)
            if n.startswith('il2cpp_to_'):  # a number conversion; plain casts between whole and real numbers keep the bits
                x, to = args[0], n[10:]
                if x[0] == 'cast' and x[1] in ('ulonglong', 'uint') and self.w.csize(self.ctype(x[2])) < self.w.csize(x[1]):
                    source, x = {1: 'byte', 2: 'ushort', 4: 'uint'}[self.w.csize(self.ctype(x[2]))], x[2]
                else: source = self.ctype(x)
                if source not in NUMERIC: source = (REAL if to in WHOLE_C else SIGNED).get(self.w.csize(source), source)
                return N('conv', [self.lower(x)], source, to)
            if n in self.w.helpers: return self.helper(re.sub(r'__\d+$', '', n[7:]), args)
            if n in self.w.extra: return self.split_off(n, args)
            if self.names and self.w.globals.get(n + '_Method', ('',))[0] in ('method', 'methodspec'):  # known by its method only
                m = self.lower(('id', n + '_Method')).v
                return self.named(self.exact(Function(n, self.w.native.ctype(self.names.signature(*m).returns).lstrip('='), [], [m], self.w.m), args), args)
            return self.intrinsic(n, args)
        while f[0] == 'cast' or f[0] == 'un' and f[1] == '*' and self.ctype(f).startswith('fn_') and not self.ctype(f).endswith('*') or f[0] == 'un' and f[1] == '*' and self.ctype(f).rstrip('*') in ('code', 'undefined', 'void') and not (f[2][0] == 'cast' and f[2][1] == 'code**'): f = f[2]
        target = self.lower(f)
        while target.k == 'cast': target = target.a[0]
        return N('pcall', [target] + [self.argument(x, None) for x in args], None, 'undefined8')

    def split_off(self, n, args):
        """Code that several functions share without being a method: array elements by value and copies of generic methods."""
        last = strip(args[-1]) if args else ('',)
        if last[0] == 'id' and self.w.globals.get(last[1], ('',))[0] in ('method', 'methodspec'):
            from .world import Function, retree
            v = self.w.globals[last[1]][1]
            item = (v[0], tuple(map(retree, v[1])), tuple(map(retree, v[2])))
            ret, params = self.w.native.prototype(*item)
            if len(args) == len(params) + self.big(ret.lstrip('=')): return self.named(Function(n, ret.lstrip('='), [c.lstrip('=') for c, _ in params], [item]), args)
        text = self.w.extra[n]
        if re.search(r'param_\d \+ 0x%x \+ \(ulonglong\) ?param_\d \* 0x10' % self.w.vtable, text): return self.helper('virtual_invoke', args)  # a virtual call with many arguments
        scale = re.search(r'param_(\d) \* 0x([0-9a-f]+)', text)
        args = [strip(args[0]), *args[1:]] if args else args  # its own code only knows an address
        c = self.pointee(self.ctype(args[0])) if args else ''
        if len(args) == 3 and scale and 'il2cpp_raise_IndexOutOfRangeException' in text and c in self.w.arrays and self.w.arrays[c][1] == int(scale[2], 16):
            kind, at = self.w.arrays[c][0], int(scale[1]) - 1
            item = lambda define: self.place(self.lv(('index', ('arrow', args[0], 'm_Items'), args[at])), self.w.csize(kind), kind, not define, define)
            if at == 2: return N('setx', [self.deref(args[1], kind, False, True), item(False)], None, kind)
            return N('setx', [item(True), self.deref(args[2], kind)], None, kind)
        raise Unsupported('unnamed function ' + n, repr(args)[:300])

    def passing(self, v):
        """Is a local pointer used for nothing but handing a buffer to calls that return a struct?"""
        if self.only_buffers is None:
            from .clean import walk
            self.only_buffers, count, given = {}, {}, {}
            for x in walk(self.body):
                if x[0] == 'id': count[x[1]] = count.get(x[1], 0) + 1
                if x[0] == 'assign' and x[1] == '=' and x[2][0] == 'id': given[x[2][1]] = given.get(x[2][1], 0) + 1
                if x[0] == 'call' and x[1][0] == 'id' and x[2] and strip(x[2][0])[0] == 'id' and x[1][1] in self.w.functions and self.big(self.w.functions[x[1][1]].returns):
                    n = strip(x[2][0])[1]
                    given[n] = given.get(n, 0) + 1
            self.only_buffers = {n for n, k in given.items() if count[n] == k}
        return v in self.only_buffers and v in self.local and v not in self.arrays

    def exact(self, fn, args):
        """Code that several generic methods share, with the types of the one that this call names."""
        g = strip(args[-1]) if args and self.names else ('',)
        known = self.w.globals.get(g[1], ('',)) if g[0] == 'id' else ('',)
        if known[0] not in ('method', 'methodspec'): return fn
        key = (fn.name, g[1])
        if key in self.w.exact: return self.w.exact[key]
        m = self.lower(g).v
        s = self.names.signature(*m)
        c = lambda t: self.w.native.ctype(t).lstrip('=')
        r = c(s.returns)
        params = [c(('ptr', s.owner)) if self.w.is_value(s.owner) else c(s.owner)] * (not s.static) + [c(p[0]) for p in s.params] + ['MethodInfo*']
        if len(args) == len(params) + self.big(r) and self.big(r) == self.big(fn.returns) and (fn.shared or any(x[0] == m[0] for x in fn.items)):
            out = Function(fn.name, r, params, fn.items, fn.m)
            out.empty = fn.empty
        else: out = fn
        self.w.exact[key] = out
        return out

    def named(self, fn, args):
        if fn.empty and len(args) > 1 and strip(args[0])[0] != 'id' and not any(strip(a)[0] == 'num' or strip(a)[0] == 'id' and self.w.globals.get(strip(a)[1], ('',))[0] in ('method', 'methodspec') for a in args[1:]): args = args[:1]  # nobody prepares arguments for code that does nothing
        hidden = self.big(fn.returns)
        if hidden and strip(args[0])[0] == 'id' and self.passing(strip(args[0])[1]):
            self.temps += 1
            call = N('call', [self.argument(x, fn.params[i] if i < len(fn.params) else None) for i, x in enumerate(args[1:])], fn, fn.returns)
            return N('setx', [N('cell', [], Access('%%b%d' % self.temps, 0, self.w.csize(fn.returns), self.w.types[fn.returns], False, True, fn.returns), fn.returns), call], 'buffer', fn.returns)
        if hidden and strip(args[0])[0] == 'id' and strip(args[0])[1] in self.local and strip(args[0])[1] not in self.arrays:  # one of several buffers: the result is kept apart, so that the copy can go if nobody reads it
            self.temps += 1
            c = fn.returns
            def buffer(use): return N('cell', [], Access('%%b%d' % self.temps, 0, self.w.csize(c), self.w.types[c], use, not use, c), c)
            call = N('call', [self.argument(x, fn.params[i] if i < len(fn.params) else None) for i, x in enumerate(args[1:])], fn, c)
            return N('comma', [N('setx', [buffer(False), call], 'buffer', c), N('setx', [self.deref(args[0], c, False, True), buffer(True)], 'buffer', c), buffer(True)], None, c)
        rest = args[1:] if hidden else args
        out = [self.argument(x, fn.params[i] if i < len(fn.params) else None) for i, x in enumerate(rest)]
        if fn.shared:
            for i, x in enumerate(out):
                if (x.k == 'ref' or x.k == 'addr' and x.a[0].k == 'cell' and x.a[0].v.size == 1) and x.a[0].k == 'cell' and len(self.taken(fn, i)) > 1:  # the type of only one of its methods
                    v = x.a[0].v
                    v.options = [t[1] for t in self.taken(fn, i) if t[0] == 'ptr' and self.w.is_value(t[1])]
                    if v.agg: v.guess, v.agg = v.agg, None
                    self.open.append(x.a[0])
        call = N('call', out, fn, fn.returns)
        if not hidden: return call
        return N('setx', [self.deref(args[0], fn.returns, False, True), call], 'buffer', fn.returns)

    def taken(self, fn, i):
        """All types that the methods behind one address have for this argument."""
        out = {}  # not a set, whose order is another one in every run
        for item in fn.items[:60]:
            s = self.names.signature(*item)
            row = ([('ptr', s.owner)] if not s.static else []) + [p[0] for p in s.params]
            if i < len(row): out[row[i]] = True
        return list(out)

    def helper(self, n, args):
        low = self.lower
        def cls(e):
            x = low(strip(e))
            if x.k != 'class': raise Unsupported('class known only at run time')
            return x.v
        if n == 'object_new': return N('new0', [], cls(args[0]), 'Object*')
        if n == 'array_new': return N('newarr', [low(args[1])], cls(args[0]), 'void*')
        if n == 'box':
            known = strip(args[0])[0] == 'id' and re.match(r'p\w*Ram0|_*DAT_', strip(args[0])[1])  # a built-in class: the boxed value tells which
            t = self.w.builtin.get(int(re.search(r'([0-9a-f]+)$', strip(args[0])[1])[1], 16)) if known else cls(args[0])
            c = self.pointee(self.ctype(args[1])) if not t else self.w.native.ctype(t).lstrip('=')
            return N('box', [self.deref(args[1], c)], t, 'Object*')
        if n == 'memory_barrier':  # volatile fields
            index = next((i for i, x in enumerate(self.w.m.methods) if self.w.m.string(x.name) == 'MemoryBarrier' and self.w.m.string(self.w.m.types[x.declaring].name) == 'Thread'), None)
            if index is None: raise Unsupported('helper ' + n)
            return N('call', [], Function('Thread__MemoryBarrier', 'void', [], [(index, (), ())], self.w.m), 'void')
        if n == 'thread_statics':
            owner = low(strip(args[0]))
            if owner.k != 'class': raise Unsupported('thread data of an unknown class')
            return N('addr', [N('load', [N('statics', [], owner.v)], (THREAD, (), 8))], None, 'void*')
        if n == 'unbox': return N('unbox', [low(args[0])], None, 'void*')
        if n == 'isinst': return N('as', [low(args[0])], cls(args[1]), 'void*')
        if n == 'raise_exception': return N('throw', [low(args[0])], None, 'void')
        if n == 'compare_exchange': return N('exchange', [self.place(self.pt(args[0]), 8, 'void*', True, True), low(args[1]), low(args[2])], None, 'void*')
        if n == 'rethrow': return N('rethrow', [], None, 'void')
        if n == 'raise_InvalidCastException': return N('badcast', [], None, 'void')
        if n.startswith('raise_') or n.startswith('new_'): return N('fault', [], n.split('_', 1)[1], 'void*')
        if n in ('memset', 'memmove'):
            size = strip(args[2])
            if size[0] != 'num': raise Unsupported(n + ' of unknown size')
            size = int(size[1].rstrip('uUlL'), 0)
            to = self.place(self.pt(args[0]), size, 'undefined1[%d]' % size, False, True)
            if n == 'memmove': return N('setx', [to, self.place(self.pt(args[1]), size, 'undefined1[%d]' % size)], None, 'void*')
            if strip(args[1]) != ('num', '0'): raise Unsupported('memset with a value')
            return N('setx', [to, N('zero', [], size, 'undefined1[%d]' % size)], None, 'void*')
        if n == 'interface_invoke':
            at = next((i for i, x in enumerate(args) if strip(x)[0] == 'id' and self.w.globals.get(strip(x)[1], ('',))[0] == 'type'), None)
            if at not in (1, 2) or strip(args[at - 1])[0] != 'num': raise Unsupported('interface call form')
            call = N('icall', [low(args[at + 1])] + [self.argument(x, None) for x in args[at + 2:]], (cls(args[at]), int(strip(args[at - 1])[1], 0)), 'undefined8')
            if at == 1: return call
            c = self.answer(*call.v) or self.pointee(self.ctype(args[0]))
            return N('setx', [self.deref(args[0], c, False, True), call], 'buffer', c)
        if n == 'virtual_invoke':
            at = next((i for i, x in enumerate(args[:2]) if strip(x)[0] == 'num'), None)
            if at is None or len(args) < at + 2: raise Unsupported('virtual call form')
            call = N('vcall', [low(args[at + 1])] + [self.argument(x, None) for x in args[at + 2:]], int(strip(args[at])[1], 0), 'undefined8')
            if at == 0: return call
            c = self.pointee(self.ctype(args[0]))
            return N('setx', [self.deref(args[0], c, False, True), call], 'buffer', c)
        if n.startswith('math_'):
            x = [low(a) for a in args]
            x = [y.a[0] if y.k == 'sub' else y for y in x]
            return N('math', x, n[5:], self.w.helpers.get('il2cpp_' + n, 'double'))
        raise Unsupported('helper ' + n)

    def answer(self, t, slot):
        """C type of the struct that a method of an interface returns."""
        d = self.w.definition(t) if t and t[0] == 'def' else None
        for i in range(d.methodStart, d.methodStart + d.methodCount) if d and d.methodCount else ():
            if self.w.m.methods[i].slot != slot: continue
            r = self.names.signature(i, t[2]).returns
            c = self.w.native.ctype(r).lstrip('=') if r[0] == 'def' and self.w.is_value(r) else None
            return c if c and self.w.is_struct(c) and self.w.types.get(c) else None

    def intrinsic(self, n, args):
        c = self.ctype(('call', ('id', n), args))
        if n in ('ABS', 'SQRT', 'FLOOR', 'CEIL', 'ROUND', 'TRUNC', 'NAN'): return N('math', [self.lower(args[0])], n, c)
        m = re.match(r'(SUB|ZEXT)(\d+)$', n)
        if m and len(m[2]) > 2:
            a = self.w.csize(self.ctype(args[0]))
            if m[1] == 'ZEXT' and strip(args[0])[0] == 'num' and int(strip(args[0])[1].rstrip('uUlL'), 0) == 0 and m[2].endswith(('16', '32')): return N('zero', [], int(m[2][-2:]), 'undefined1[%s]' % m[2][-2:])
            if m[1] == 'ZEXT' and m[2].startswith(str(a)): return N('concat', [N('zero', [], int(m[2][len(str(a)):]) - a, ''), self.lower(args[0])], (int(m[2][len(str(a)):]) - a, a), 'undefined1[%s]' % m[2][len(str(a)):])
            if m[1] == 'SUB' and m[2].startswith(str(a)): return N('sub', [self.lower(args[0])], (int(strip(args[1])[1], 0), int(m[2][len(str(a)):])), {1: 'undefined1', 2: 'undefined2', 4: 'undefined4', 8: 'undefined8'}.get(int(m[2][len(str(a)):]), ''))
        m = re.match(r'(SUB|CONCAT|ZEXT|SEXT)(\d)(\d)$', n)
        if m:
            a, b = int(m[2]), int(m[3])
            if m[1] == 'CONCAT':
                high, low = self.lower(args[0]), self.lower(args[1])
                if high.k == low.k == 'cell' and high.v.store == low.v.store and high.v.lo == low.v.lo + b and (high.v.size, low.v.size) == (a, b): return N('cell', [], Access(low.v.store, low.v.lo, a + b, None, True, False, c), c)
                return N('concat', [high, low], (a, b), c)
            if m[1] == 'SUB': return N('sub', [self.lower(args[0])], (int(args[1][1], 0), b), c)
            return N('cast', [self.lower(args[0])], None, {1: 'byte', 2: 'ushort', 4: 'uint', 8: 'ulonglong'}[b] if m[1] == 'ZEXT' else {1: 'sbyte', 2: 'short', 4: 'int', 8: 'longlong'}[b])
        raise Unsupported('unnamed function' if re.search(r'[0-9a-fA-F]{7,}', n) else 'intrinsic ' + n)

    # ---- statements -----------------------------------------------------------------------------
    def statements(self, body):
        out = []
        for s in body:
            try: out += self.statement(s)
            except Unsupported as e:
                if self.w.lenient is None: raise
                self.w.lenient.append('%s %s | %s' % (e, getattr(e, 'detail', '')[:200], repr(s)[:300]))
        return out

    def exception(self, number):
        if self.w.catches[number] in ('finally', 'System.Object'): return ('prim', 28)
        return ('def', self.w.by_name[self.w.catches[number] + '`0'], ())

    def statement(self, s):
        k = s[0]
        if k == 'expr':
            e = s[1]
            if e[0] == 'assign': return [self.assign(e)]
            if e[0] == 'comma': return [y for x in e[1] for y in self.statement(('expr', x))]
            if e[0] == 'post': return [N('set', [self.target(e[2]), N('bin', [self.lower(e[2]), N('num', [], 1, 'int')], e[1][0], self.ctype(e[2]))], None, self.ctype(e[2]))]
            x = self.lower(e)
            if x.k == 'setx': return [N('set', x.a, x.v, x.c)]
            if x.k in ('cell', 'load', 'num', 'null', 'cast', 'bin', 'un') and not effects(x): return []
            return [N('do', [x])]
        if k == 'if': return [N('if', [self.lower(s[1])], (self.statements(s[2]), self.statements(s[3])))]
        if k == 'while': return [N('while', [self.lower(s[1])], self.statements(s[2]))]
        if k == 'dowhile': return [N('dowhile', [self.lower(s[2])], self.statements(s[1]))]
        if k == 'for':
            first = self.statement(('expr', s[1])) if s[1] else []
            step = self.statement(('expr', s[3])) if s[3] else []
            return first + [N('for', [self.lower(s[2]) if s[2] else N('num', [], True, 'bool')], (step, self.statements(s[4])))]
        if k == 'switch': return [N('switch', [self.lower(s[1])], self.statements(s[2]))]
        if k == 'case': return [N('case', [self.lower(s[1])])]
        if k == 'try': return [N('try', [], (self.statements(s[1]), [N('set', [self.target(s[3]), N('caught', [], self.exception(s[2]), 'Object*')], None, 'Object*')] + self.statements(s[4])), self.exception(s[2]))]
        if k == 'return':
            if s[1] is None: return [N('return')]
            if strip(s[1]) == ('id', '__return_storage_ptr__'):
                c = self.returns[:-1]
                return [N('return', [self.place(('<return>', 0, []), self.w.csize(c), c)])]
            if self.returns == 'void': return self.statement(('expr', s[1])) + [N('return')]
            return [N('return', [self.lower(s[1])])]
        if k == 'raise': return [N('fault', [], s[1])]
        if k == 'block': return self.statements(s[1])
        if k in ('label', 'goto'): return [N(k, [], s[1])]
        return [N(k)]


def effects(n):
    """Does evaluating this do anything besides producing a value?"""
    return n.k in ('call', 'icall', 'pcall', 'vcall', 'setx', 'new', 'throw', 'fault', 'badcast') or any(effects(x) for x in n.a)
