"""Removes what IL2CPP adds around the original logic: lazy metadata setup, class initialisation, GC barriers, null and bounds checks."""
import re
from .layout import DEFAULT
from .lower import Unsupported

RAISE = {'il2cpp_raise_NullReferenceException': 'null', 'il2cpp_raise_IndexOutOfRangeException': 'index'}
ALWAYS = (('num', '1'), ('id', 'true'))
STOPS = ('return', 'goto', 'break', 'continue', 'raise')


def called(e):
    return e[1][1] if e and e[0] == 'call' and e[1][0] == 'id' else None


DROPPED = ('il2cpp_init_metadata', 'il2cpp_write_barrier', 'il2cpp_class_init', 'il2cpp_class_setup', 'il2cpp_method_setup',
           'il2cpp_null_check', 'il2cpp_array_check')


def strip_cast(e):
    while e[0] == 'cast': e = e[2]
    return e


def type_global(e):
    e = strip_cast(e)
    return e[0] == 'id' and e[1].split('__')[0].endswith('_TypeInfo') or e[0] == 'id' and '_TypeInfo__' in e[1]


def walk(node):
    """Every tuple inside a tree, itself included."""
    if isinstance(node, tuple):
        yield node
        for x in node[1:]: yield from walk(x)
    elif isinstance(node, list):
        for x in node: yield from walk(x)


PLUMBING = re.compile(r'il2cpp_|thunk_|(SUB|CONCAT|ZEXT|SEXT)\d|(SQRT|ABS|NAN|LOCK|UNLOCK|ROUND|FLOOR|CEIL)$')


def contents(node):
    """How many cases there are, and which functions are called and which texts are used, apart from what IL2CPP adds."""
    cases, seen, left = 0, set(), [node]
    while left:
        x = left.pop()
        if isinstance(x, tuple):
            if x[0] == 'call' and x[1][0] == 'id':
                if x[1][1] == 'il2cpp_init_metadata': continue
                if not PLUMBING.match(x[1][1]): seen.add(x[1][1])
            elif x[0] == 'id' and str(x[1]).startswith('StringLiteral_'): seen.add(x[1])
            elif x[0] in ('case', 'default'): cases += 1
            left += x[1:]
        elif isinstance(x, list): left += x
    return cases, seen


def dropped(before, after):
    """What the cleaning removed although it belongs to the original logic, or None. The comparison starts with the cleaned code, so it cannot see this itself."""
    (a, x), (b, y) = contents(before), contents(after)
    return ', '.join(sorted(x - y)) or (a > b and '%d of %d cases' % (a - b, a)) or None


def rewrite(node, f):
    """Bottom-up copy of a tree with f applied to every tuple."""
    if isinstance(node, tuple): return f(tuple(rewrite(x, f) for x in node))
    if isinstance(node, list): return [rewrite(x, f) for x in node]
    return node


def thrown(statements):
    """Older versions make the exception of a failing check themselves: 'x = new_IndexOutOfRange(); raise(x)'."""
    out = []
    for s in statements:
        if s[0] != 'expr': s = tuple(thrown(x) if isinstance(x, list) else x for x in s)
        elif (called(s[1]) or '').startswith('il2cpp_raise_exception') and s[1][2]:
            x, before = strip_cast(s[1][2][0]), out[-1][1] if out and out[-1][0] == 'expr' else ('',)
            kept = before[0] == 'assign' and before[1] == '=' and before[2] == x
            made = re.fullmatch(r'il2cpp_new_(\w+?Exception)(__\d+)?', (called(strip_cast(before[3])) if kept else called(x)) or '')
            if made and made[1] != 'ArrayTypeMismatchException':
                if kept: out.pop()
                s = ('expr', ('call', ('id', 'il2cpp_raise_' + made[1]), []))
        out.append(s)
    return out


def rounding(statements):
    """Math.Round as the compiler writes it out: the nearest whole number, halves to the even one."""
    def called(e): return [x for x in walk(e) if x[0] == 'call' and x[1][0] == 'id' and not x[1][1].startswith('il2cpp_to_') and x[1][1] != 'il2cpp_class_init']

    def match(t):
        """The assignment that takes the place of this 'if', if it is one."""
        if t[0] != 'if' or not t[3]: return None
        nearest = [x for x in walk(list(t[2:4])) if x[0] == 'assign' and x[1] == '=' and strip_cast(x[3])[0] == 'call' and strip_cast(x[3])[1][1] in ROUNDING]
        if len(nearest) != 2 or nearest[0][2] != nearest[1][2]: return None
        down, up = [strip_cast(x[3])[2][0] for x in nearest]
        if down[0] != 'bin' or up[0] != 'bin' or down[2] != up[2] or sorted((down[1], up[1])) != ['+', '-'] or down[3] != ('num', '0.5') or up[3] != ('num', '0.5'): return None
        if any(x[1][1] not in ROUNDING and x[1][1] != 'il2cpp_math_modf' for x in called(t)): return None
        numbers = {y[1].lstrip('-') for y in walk(t) if y[0] == 'num'}
        if not {'0.5', '1.0'} <= numbers <= {'0.5', '1.0', '1', '1U', '0', '0.0', '-0.5'}: return None
        return ('expr', ('assign', '=', nearest[0][2], ('call', ('id', 'ROUND'), [down[2]])))

    out = []
    for s in statements:
        s = tuple(rounding(x) if isinstance(x, list) else x for x in s)
        r = match(s)
        if r:
            s = r
            x = r[1][3][2][0]
            before = out[-1][1] if out and out[-1][0] == 'expr' else ('',)
            if before[0] == 'assign' and strip_cast(before[3])[0] == 'call' and strip_cast(before[3])[1] == ('id', 'il2cpp_math_modf'): out.pop()
        out.append(s)
    return out


ROUNDING = ('il2cpp_math_Math_Ceiling', 'il2cpp_math_Math_Floor', 'il2cpp_math_ceilf', 'il2cpp_math_floorf', 'il2cpp_math_ceil', 'il2cpp_math_floor')


def is_flag(e): return e[0] == 'id' and (e[1][1:].startswith('Ram0') and e[1][0] not in 'lp' or e[1].startswith('DAT_'))


def zero(e): return e in (('num', '0'), ('num', '0x0'), ('chr', "'\\0'")) or e[0] == 'cast' and zero(e[2])


def terms(c):
    """Conditions of a && chain, in order."""
    return terms(c[2]) + terms(c[3]) if c[0] == 'bin' and c[1] == '&&' else [c]


def null_test(c, positive=True):
    """True for 'p != 0' (or 'p == 0'), with assignments before it allowed."""
    if c[0] == 'comma': c = c[1][-1]
    return c[0] == 'bin' and c[1] == ('!=' if positive else '==') and zero(c[3])


def bounds_test(c, positive=True):
    """'index < length' (or 'length <= index'). Only generated checks can end in the index error, so the operands need no proof."""
    if c[0] == 'comma': c = c[1][-1]
    if c[0] != 'bin': return False
    if not positive and (c[1] == '<' and c[3][0] == 'num' or c[1] == '>' and c[2][0] == 'num'): return True  # length < constant
    return c[1] in (('<', '>') if positive else ('<=', '>=')) or c[1] == ('!=' if positive else '==') and zero(c[3])


def opposite(c):
    if c[0] == 'un' and c[1] == '!': return c[2]
    if c[0] == 'bin' and c[1] in ('==', '!='): return ('bin', '!=' if c[1] == '==' else '==', c[2], c[3])
    return ('un', '!', c)


def steps(c, positive):
    """A condition that guards a failure, as ('do', expression) and ('test', condition) steps in evaluation order."""
    if c[0] == 'comma': return [('do', x) for x in c[1][:-1]] + steps(c[1][-1], positive)
    if c[0] == 'bin' and c[1] == ('&&' if positive else '||'): return steps(c[2], positive) + steps(c[3], positive)
    if c[0] == 'un' and c[1] == '!' and (c[2][0] != 'bin' or c[2][1] not in ('&&', '||')):
        *before, (what, last) = steps(c[2], not positive)
        return [*before, (what, opposite(last) if what == 'test' else last)]  # the test itself keeps its meaning
    return [('test', c)]


def effects(c):
    """Assignments and calls that happen while evaluating a dropped test."""
    if c[0] == 'comma': return [('expr', x) for x in c[1][:-1]] + effects(c[1][-1])
    out = []
    for x in c[2:4] if c[0] == 'bin' else ():
        if x[0] == 'assign': out.append(('expr', x))
    return out


def constant(e):
    return int(e[1].rstrip('uUlL'), 0) if e[0] == 'num' and '.' not in e[1] else None


class Cleaner:
    def __init__(self, generic=None, layout=DEFAULT):
        self.lookups, self.count = {}, '0x%x' % layout['offsets']  # where a class keeps the number of its interfaces
        self.generic = generic  # names the entries of the run-time tables of shared generic code

    def table(self, e):
        """(table, byte offset) of a pointer into the run-time table of the method or its class."""
        whole, e = e, strip_cast(e)
        METHOD = ('id', 'method')
        if e == ('arrow', METHOD, 'rgctx_data'): return 'm', 0, 1 if whole[0] == 'cast' and not whole[1].endswith('*') else 8
        if e[0] == 'un' and e[1] == '*':
            x = strip_cast(e[2])
            if x[0] == 'un' and x[1] == '&' and strip_cast(x[2])[0] in ('arrow', 'dot') and strip_cast(x[2])[2] == 'field_0xc0' and strip_cast(strip_cast(x[2])[1]) in (('arrow', METHOD, 'klass'), ('arrow', ('id', '__this'), 'klass')):
                return 'c', 0, 1 if e[2][0] == 'cast' and not e[2][1].endswith('**') else 8
        if e[0] == 'bin' and e[1] == '+':
            t, n = self.table(e[2]), constant(strip_cast(e[3]))
            if t and n is not None: return t[0], t[1] + n * t[2], t[2]
        return None

    def lookup(self, t):
        """Reads from those tables are classes and methods like any other."""
        r = None
        if t[0] == 'un' and t[1] == '*': r = self.table(t[2])
        elif t[0] == 'index' and constant(strip_cast(t[2])) is not None:
            r = self.table(t[1])
            if r: r = r[0], r[1] + 8 * constant(strip_cast(t[2])), 8
        if not r or r[1] % 8: return t
        name = self.generic(r[0], r[1] // 8)
        return ('id', name) if name else t

    # ---- catch blocks ---------------------------------------------------------------------------
    def guards(self, body):
        """The marks left by the decompile step become try statements: ('try', body, number, exception, catch)."""
        numbers = sorted({int(x[1][11:]) for x in walk(body) if x[0] == 'id' and x[1].startswith('il2cpp_try_')}, key=lambda n: sum(x == ('id', 'il2cpp_in_%d' % n) for x in walk(body)))
        if numbers: body = self.unmark_failures(body)
        for n in numbers: body = self.guard(body, n)
        left = sorted({x[1] for x in walk(body) if x[0] == 'id' and re.match(r'il2cpp_(in|try|leave|caught|exception)_\d', x[1])})
        if left: raise Unsupported('mark of a try block that is left over', ' '.join(left))
        return body

    def final(self, statements, caught):
        """Does the program leave the loop with these statements after the test for an exception?"""
        for i, s in enumerate(statements):
            if s[0] == 'if' and any(x == caught for x in walk(s[1])):
                rest = statements[i:]
                return not self.falls(rest[-1]) and not self.continues(rest) and not any(x[0] == 'goto' for x in walk(rest))
            if any(x == caught for x in walk(s)):
                if s[0] in ('while', 'dowhile', 'for', 'switch'): return False
                return any(isinstance(x, list) and self.final(x, caught) for x in s[1:])
        return False

    def unmark_failures(self, statements):
        """Failing checks are shared by the whole function; what fails is the access itself."""
        out = []
        for s in statements:
            if s[0] == 'expr' and called(s[1]) in RAISE:
                while out and out[-1][0] == 'expr' and out[-1][1][0] == 'id': out.pop()
            out.append(tuple(self.unmark_failures(x) if isinstance(x, list) else x for x in s))
        return out

    def instead(self, statements, what):
        """'what' in the place of every 'break'."""
        return [what if s == ('break',) else tuple(self.instead(x, what) if isinstance(x, list) else x for x in s) if s[0] in ('if', 'block', 'try') else s for s in statements]

    def leaves_for(self, statements, label):
        """A jump to what comes next anyway is not needed."""
        out = list(statements)
        if out and out[-1] == ('goto', label): out.pop()
        elif out and out[-1][0] in ('if', 'block', 'try'): out[-1] = tuple(self.leaves_for(x, label) if isinstance(x, list) else x for x in out[-1])
        elif out and out[-1][0] in ('while', 'dowhile', 'for'): out[-1] = tuple(self.breaking(x, label) if isinstance(x, list) else x for x in out[-1])
        return out

    def breaking(self, statements, label):
        out = []
        for s in statements:
            if s == ('goto', label): s = ('break',)
            elif s[0] in ('if', 'block', 'try'): s = tuple(self.breaking(x, label) if isinstance(x, list) else x for x in s)
            out.append(s)
        return out

    def guard(self, body, n):
        start, leave, caught, value, inside = (('id', 'il2cpp_%s_%d' % (x, n)) for x in ('try', 'leave', 'caught', 'exception', 'in'))

        def has(x, *what): return any(y in what for y in walk(x))

        def is_set(s, what): return s[0] == 'expr' and s[1][0] == 'assign' and s[1][2] == what

        def calls(statements, marked):
            """First call that has the mark of this try block, or has none."""
            before = False
            for s in statements:
                if s[0] == 'expr' and before == marked and any(x[0] == 'call' and not (called(x) or '').startswith(DROPPED) and called(x) not in RAISE for x in walk(s)): return s
                for x in s[1:]:
                    r = calls(x, marked) if isinstance(x, list) else None
                    if r: return r
                if s[0] != 'expr' or s[1][0] != 'id': before = False
                elif s[1] == inside: before = True
            return None

        def risky(statements): return calls(statements, False)

        def forget(rows, only=None):
            """Without the statements that note the exception (in one certain local), which matter in the catch block only."""
            def note(x): return x[0] == 'assign' and x[1] == '=' and strip_cast(x[3]) == value and only in (None, x[2])

            def visit(t):
                if t[0] == 'expr' and note(t[1]): return ('drop',)
                if t[0] == 'comma' and any(note(x) for x in t[1]):
                    rows = [x for x in t[1][:-1] if not note(x)] + t[1][-1:]
                    return ('comma', rows) if len(rows) > 1 else rows[0]
                return t
            return self.without(rewrite(rows, visit))

        def certain(code):
            """The catch block of a finally block tests whether there is an exception."""
            homes = [x[1][2] for x in code if x[0] == 'expr' and x[1][0] == 'assign' and x[1][1] == '=' and strip_cast(x[1][3]) == value and sum(y[0] == 'assign' and y[2] == x[1][2] for y in walk(code)) == 1]
            homes += [v for v in held if v not in homes and not any(y[0] == 'assign' and y[2] == v for y in walk(code)) and any(y[0] == 'call' and called(y) == 'il2cpp_rethrow' and strip_cast(y[2][0]) == v for y in walk(code))]
            if homes: code = [x if x[0] == 'expr' and x[1][0] == 'assign' and x[1][2] in homes else rewrite([x], lambda t: value if t in homes else t)[0] for x in code]

            def fold(statements):
                out = []
                for s in statements:
                    if s[0] == 'if' and s[1][0] == 'bin' and s[1][1] in ('==', '!=') and strip_cast(s[1][2]) == value and zero(s[1][3]):
                        out += fold(s[2] if s[1][1] == '!=' else s[3])
                    else: out.append(tuple(fold(x) if isinstance(x, list) else x for x in s))
                    if out and not self.falls(out[-1]): break
                return out
            return fold(code)

        def inner(statements, repeats=False):
            """'while (true) { …; if (caught) break; } handler' has the handler of an exception behind the loop: puts it into the loop."""
            ends = lambda i: statements[i + 1] if i + 1 < len(statements) and (statements[i + 1][0] == 'raise' or statements[i + 1][0] == 'expr' and called(statements[i + 1][1]) in RAISE) else True
            out = [tuple(inner(x, (s[0] == 'while' and s[1] in ALWAYS or s[0] == 'dowhile' and s[2] in ALWAYS) and ends(i)) if isinstance(x, list) and has(x, caught) else x for x in s) for i, s in enumerate(statements)]
            for i, s in enumerate(out):
                k = 2 if s[0] == 'while' and s[1] in ALWAYS else 1 if s[0] == 'dowhile' and s[2] in ALWAYS else 0
                j = next((j for j, x in enumerate(s[k]) if x[0] == 'if' and has(x[1], caught) and x[2] == [('break',)] and not x[3]), None) if k else None
                if j is None: continue
                rest, others = out[i + 1:], s[k][:j] + s[k][j + 1:]
                if isinstance(repeats, tuple): rest = self.instead(rest, repeats)
                back = not rest or self.falls(rest[-1])
                if self.breaks(others) or self.breaks(rest) or back and (i or not repeats): continue
                return out[:i] + [s[:k] + (others[:j] + [('if', s[k][j][1], rest + [('continue',)] * back, [])] + others[j:],) + s[k + 1:]]
            return out

        def alone(rows):
            """Does nobody jump into these statements?"""
            labels = {x[1] for x in walk(rows) if x[0] == 'label'}
            jumps = lambda x: sorted(y[1] for y in walk(x) if y[0] == 'goto' and y[1] in labels)
            return not labels or jumps(rows) == jumps(body)

        def leaving(statements, follow=None):
            """A 'break' in front of a jump, a return or an exception is just that."""
            out = []
            for i, s in enumerate(statements):
                t = next((x for x in statements[i + 1:] if x[0] != 'label'), follow)
                if t and not (t[0] in ('goto', 'raise', 'return') or t[0] == 'expr' and called(t[1]) in RAISE): t = None
                if has(s, caught):
                    k = 2 if s[0] == 'while' and s[1] in ALWAYS else 1 if s[0] == 'dowhile' and s[2] in ALWAYS else 0
                    if k and t: s = s[:k] + (self.instead(s[k], t),) + s[k + 1:]
                    s = tuple(leaving(x, t if s[0] in ('if', 'block') else None) if isinstance(x, list) and has(x, caught) else x for x in s)
                out.append(s)
            return out

        def build(rest):
            last = max((i for i, s in enumerate(rest) if has(s, inside, caught, value)), default=-1)
            for i in range(last + 1, len(rest)):  # up to where the exception is thrown again
                if any(x[0] == 'call' and called(x) == 'il2cpp_rethrow' and strip_cast(x[2][0]) in held for x in walk(rest[i])) and not any(has(s, ('id', 'il2cpp_rethrow')) for s in rest[last + 1:i]): last = i
            part, after, found, tail, outside = rest[:last + 1], rest[last + 1:], [], [], []

            def visit(statements, follow, loop, top):
                for i, s in enumerate(statements):
                    if not has(s, caught): continue
                    later = statements[i + 1:]
                    if s[0] == 'if' and s[1][0] == 'bin' and s[1][1] in ('==', '!=') and strip_cast(s[1][2]) == caught and zero(s[1][3]):
                        then, code = (s[2], s[3]) if s[1][1] == '==' else (s[3], s[2])
                        then = [x for x in then if not is_set(x, leave) and x != ('expr', inside)]
                        before, moved = list(statements[:i]), []
                        while before and (before[-1][0] == 'expr' and before[-1][1][0] == 'assign' and strip_cast(before[-1][1][3]) == value or before[-1] == ('expr', inside)): moved.insert(0, before.pop())
                        code = certain(moved + list(code))
                        if top and later and code and self.falls(code[-1]) and risky(later) and not risky(then):  # both go on with what comes next
                            found.append(code)
                            tail.extend(later)
                            return before + then
                        for x in ([later] if later else []) + follow:
                            if code and not self.falls(code[-1]): break
                            code += x
                        code = certain(code)
                        if loop and (not code or self.falls(code[-1])): raise Unsupported('catch block inside a loop')
                        if any(y[0] in ('break', 'continue') for y in walk(code)) and loop: raise Unsupported('catch block inside a loop')
                        found.append(code)
                        rest = later if not then or self.falls(then[-1]) else []
                        if risky(then) or top and risky(rest):
                            both = then + rest
                            if not top and code and not self.falls(code[-1]) and not self.falls(both[-1]) and not calls(both, True) and not self.breaks(both) and not self.continues(both) and alone(both):
                                outside.append([('label', 'after_try_%d_%d' % (n, len(outside))), *both])
                                return before + [('goto', outside[-1][0][1])]
                            if not top or not code or self.falls(code[-1]): raise Unsupported('code between try and catch', 'nested' * (not top) + ' continues' * bool(not code or self.falls(code[-1])) + ' marked' * bool(calls(both, True)) + ' falls' * self.falls(both[-1]) + ' breaks' * self.breaks(both) + ' repeats' * self.continues(both) + ' labels' * (not alone(both)) + repr(code[-1:])[:300])
                            tail.extend(then + rest)
                            return before
                        return before + then + rest
                    if s[0] in ('while', 'dowhile', 'for', 'switch'): inner, deeper = [], True
                    else: inner, deeper = ([later] if later else []) + (follow if not top else []), loop
                    return statements[:i] + [tuple(visit(x, inner, deeper, False) if isinstance(x, list) and has(x, caught) else x for x in s)] + later
                return statements
            body = visit(part, [], False, True)
            if len(found) != 1 or has(found[0], caught): raise Unsupported('catch block that does not fit')

            def lift_out(statements):
                """Code that runs after the try block but was placed inside it moves behind it."""
                out, before = [], False
                for i, s in enumerate(statements):
                    if s[0] == 'expr' and not before and calls([s], False):
                        rest = statements[i:]
                        while out and out[-1][0] == 'expr' and not has(out[-1], inside) and (len(out) < 2 or out[-2] != ('expr', inside)): rest.insert(0, out.pop())
                        if calls(rest, True) or self.falls(rest[-1]) or any(x[0] in ('label', 'break', 'continue') for x in walk(rest)): return statements
                        outside.append([('label', 'after_try_%d_%d' % (n, len(outside))), *rest])
                        return out + [('goto', outside[-1][0][1])]
                    before = s == ('expr', inside) if s[0] == 'expr' else False
                    out.append(tuple(lift_out(x) if isinstance(x, list) else x for x in s))
                return out
            body = lift_out(body)
            if outside:
                rest = tail + after
                past = [('goto', 'past_try_%d' % n)] if rest and self.falls(rest[-1]) else []
                if not rest and (not body or self.falls(body[-1]) or not found[0] or self.falls(found[0][-1])): raise Unsupported('code after a try block without a place')
                if not rest: body = self.leaves_for(body, outside[0][0][1])
                tail, after = rest + past + [y for x in outside for y in x] + [('label', x[1]) for x in past], []
            for x, marked, why in ((found[0], True, 'catch block that belongs to the try block'), (after, True, 'try block that goes on elsewhere'), (body, False, 'foreign code in a try block')):
                if calls(x, marked): raise Unsupported(why, repr(calls(x, marked))[:400])
            labels = [x[1] for y in (body, found[0], tail, after) for x in walk(y) if x[0] == 'label']
            if len(labels) != len(set(labels)): raise Unsupported('catch block with shared labels')
            for x in [x for x in walk(body) if x[0] == 'assign' and x[1] == '=' and strip_cast(x[3]) == value]:  # noted in the try block, needed in the catch block
                if has(found[0], x[2]) and not any(y[0] == 'assign' and y[2] == x[2] for y in walk(found[0])): raise Unsupported('catch block that lost its exception', repr(x[2]))
            body, tail, after = forget(body), forget(tail), forget(after)
            clean = lambda x: self.without(rewrite(x, lambda t: ('drop',) if t == ('expr', inside) or is_set(t, leave) else ('id', 'caught_%d' % n) if t == value else t))
            return [('try', clean(body), n, ('id', 'caught_%d' % n), clean(found[0]))] + clean(tail + after)

        def find(statements):
            """The mark of the start may be in one of several branches: the try block begins with the first statement that belongs to it."""
            at = [i for i, s in enumerate(statements) if has(s, start, inside, caught)]
            if not at: return statements
            s = statements[at[0]]
            if len(at) == 1 and s[0] != 'expr':
                k = [i for i, x in enumerate(s) if isinstance(x, list) and has(x, start, inside, caught)]
                if len(k) == 1 and not (s[0] in ('while', 'dowhile', 'for') and self.final(s[k[0]], caught)):
                    return statements[:at[0]] + [s[:k[0]] + (find(s[k[0]]),) + s[k[0] + 1:]] + statements[at[0] + 1:]
            drop = lambda rows: [tuple(drop(x) if isinstance(x, list) else x for x in y) for y in rows if not is_set(y, start)]
            return statements[:at[0]] + build(drop(statements[at[0]:]))
        held = [x[2] for x in walk(body) if x[0] == 'assign' and x[1] == '=' and (x[2][0] == 'id' or x[2][0] == 'dot' and x[2][1][0] == 'id') and strip_cast(x[3]) == value]
        for v in held:  # locals that hold nothing but the exception
            if v[0] == 'id' and all(strip_cast(x[3]) == value for x in walk(body) if x[0] == 'assign' and x[2] == v) and not any(x[0] == 'un' and x[1] == '&' and x[2] == v for x in walk(body)):
                body = rewrite(forget(body, v), lambda t: value if t == v else t)
        body = leaving(body)
        return find(inner(body))

    def run(self, body, plain=False):
        """The body without what the compiler added. 'plain' leaves all checks and jumps as they are, for comparing against."""
        def resolved(e):
            """The function that loads a global returns what it loaded."""
            return e[2][0][2] if isinstance(e, tuple) and e and (called(e) or '').startswith('il2cpp_init_metadata') and e[2] and e[2][0][:2] == ('un', '&') else e
        def turned(t):
            """Generic methods of interfaces are called as f(method, object, arguments)."""
            if t[0] == 'assign' and t[1] == '=' and t[2][0] == 'id' and t[2][1].endswith('_Method'): return ('num', '0')  # a register that was kept equal to it
            if t[0] != 'expr': t = tuple(resolved(x) if isinstance(x, tuple) else [resolved(y) for y in x] if isinstance(x, list) else x for x in t)
            return ('call', t[1], t[2][1:] + [t[2][0]]) if t[0] == 'call' and t[1][0] == 'id' and len(t[2]) > 1 and strip_cast(t[2][0]) == ('id', t[1][1] + '_Method') else t
        body = rounding(rewrite(self.guards(thrown(body)), turned))
        if self.generic:
            homes = [x for x in walk(body) if x[0] == 'assign' and strip_cast(x[3]) == ('id', 'method')]
            for x in homes:  # the method itself is sometimes kept on the stack
                if sum(y[0] == 'assign' and y[2] == x[2] for y in walk(body)) == 1:
                    body = rewrite(self.without(rewrite(body, lambda t: ('drop',) if t == ('expr', x) else t)), lambda t: ('id', 'method') if t == x[2] else t)
            for _ in range(2): body = rewrite(body, self.lookup)
        body = self.simplify(body)
        for _ in range(3):
            before = body
            if plain: body = self.simplify(body)
            else:
                body = self.drop_labels(self.resolve_jumps(body))
                body = self.drop_labels(self.simplify(self.settle(body, None)))
            alone = {x: rows[0] for x, rows in self.lookups.items() if all(r == rows[0] for r in rows)}
            if alone: body = rewrite(body, lambda t: self.invoke(t, alone))
            if body == before: break
        body = self.halves(self.settled(self.circles(body) if not plain else body), True)
        if any(x[0] == 'assign' and x[2][0] == 'id' and self.fixed(x[3]) for x in walk(body)): body = self.carried(body)
        return body

    def fixed(self, e):
        e = strip_cast(e)
        if self.generic and e == ('arrow', ('id', 'method'), 'klass'): return e  # the way to the run-time table
        return e if e[0] == 'id' and (type_global(e) or e[1].endswith('_Method') or '_Method__' in e[1]) else None

    def carried(self, body):
        """Uses of a local see the class or method it was last given."""
        def assigned(x): return {y[2] for y in walk(x) if y[0] in ('assign', 'post', 'un') and (y[0] == 'assign' or y[1] in ('++', '--', '&')) and isinstance(y[2], tuple) and y[2][0] == 'id'}

        def value(e, env):
            if not env: return e
            e = known(e, env)
            return rewrite(e, self.lookup) if self.generic else e

        def known(e, env):
            if e[0] == 'assign' and e[2][0] == 'id': return ('assign', e[1], e[2], rewrite(e[3], lambda t: env.get(t, t) if t[0] == 'id' else t))
            return rewrite(e, lambda t: env.get(t, t) if t[0] == 'id' else t)

        def sweep(statements, env):
            out = []
            for s in statements:
                k = s[0]
                if k == 'expr':
                    changed = assigned(s[1])
                    e = value(s[1], env if s[1][0] == 'assign' and len(changed) <= 1 or not changed else {a: b for a, b in env.items() if a not in changed})
                    for a in changed: env.pop(a, None)
                    if e[0] == 'assign' and e[1] == '=' and e[2][0] == 'id' and self.fixed(e[3]): env[e[2]] = self.fixed(e[3])
                    out.append(('expr', e))
                elif k == 'if':
                    changed = assigned(s[1])
                    for a in changed: env.pop(a, None)
                    a, b = dict(env), dict(env)
                    out.append(('if', value(s[1], env), sweep(s[2], a), sweep(s[3], b)))
                    left = [x for x, y in ((a, s[2]), (b, s[3])) if not y or self.falls(y[-1])] or [a]
                    env.clear()
                    env.update({x: y for x, y in left[0].items() if all(z.get(x) == y for z in left)})
                elif k in ('while', 'dowhile', 'for', 'switch', 'block', 'try'):
                    for a in assigned(s): env.pop(a, None)
                    row = []
                    for x in s[1:]:
                        if isinstance(x, list): row.append(sweep(x, dict(env)))
                        elif isinstance(x, tuple): row.append(value(x, env))
                        else: row.append(x)
                    out.append((k, *row))
                else:
                    if k in ('label', 'case', 'default'): env.clear()
                    out.append(tuple(value(x, env) if isinstance(x, tuple) else x for x in s))
            return out
        body = sweep(body, {})
        used = {}
        for x in walk(body):
            if x[0] == 'id': used[x] = used.get(x, 0) + 1
        for x in walk(body):
            if x[0] == 'assign' and x[2] in used and x[1] == '=': used[x[2]] -= 1
        return self.without(rewrite(body, lambda t: ('drop',) if t[0] == 'expr' and t[1][0] == 'assign' and t[1][2][0] == 'id' and not used.get(t[1][2], 1) and self.fixed(t[1][3]) else t))

    def settled(self, body):
        """Locals that only ever hold one class or method are that class or method."""
        values = {}
        for x in walk(body):
            if x[0] == 'assign' and x[2][0] == 'id': values.setdefault(x[2], []).append(strip_cast(x[3]) if x[1] == '=' else None)
            elif x[0] in ('post', 'un') and x[1] in ('++', '--', '&') and x[2][0] == 'id': values.setdefault(x[2], []).append(None)
        fixed = {k: v[0] for k, v in values.items() if v[0] and all(x == v[0] for x in v) and v[0][0] == 'id' and (type_global(v[0]) or v[0][1].endswith('_Method') or '_Method__' in v[0][1])}
        if not fixed: return body
        body = rewrite(body, lambda t: ('drop',) if t[0] == 'expr' and t[1][0] == 'assign' and t[1][2] in fixed else t)
        return rewrite(self.without(body), lambda t: fixed.get(t, t) if t[0] == 'id' else t)

    def halves(self, body, top=False):
        """A number that is stored as two halves, one behind the other: x._0_4_ = SUB84(v, 0); x._4_4_ = (int)((ulonglong)v >> 0x20);"""
        def low(e):
            e = strip_cast(e)
            return strip_cast(e[2][0]) if e[0] == 'call' and e[1] == ('id', 'SUB84') and constant(strip_cast(e[2][1])) == 0 else None
        def high(e):
            e = strip_cast(e)
            if e[0] == 'bin' and e[1] == '>>' and constant(strip_cast(e[3])) == 32: return strip_cast(e[2])
            return strip_cast(e[2][0]) if e[0] == 'call' and e[1] == ('id', 'SUB84') and constant(strip_cast(e[2][1])) == 4 else None
        def half(s, which, part):
            if s[0] != 'expr' or s[1][0] != 'assign' or s[1][1] != '=': return None
            to, v = s[1][2], which(s[1][3])
            return (to[1], v) if v and v[0] == 'id' and to[0] == 'dot' and to[2] == part else None
        def joined(t):
            if t[0] != 'call' or t[1] != ('id', 'CONCAT44'): return t
            v, u = high(t[2][0]), low(t[2][1])  # the lower half of a number and of its negation are the same
            return v if v and u and (v == u or given.get(v) == [('un', '-', u)] or given.get(u) == [('un', '-', v)]) else t
        if top:
            given = {}
            for x in walk(body):
                if x[0] == 'assign' and x[2][0] == 'id': given.setdefault(x[2], []).append(strip_cast(x[3]) if x[1] == '=' else None)
            body = rewrite(body, joined)
        out = []
        for i, s in enumerate(body):
            a = half(s, low, '_0_4_') or half(s, high, '_4_4_')
            hit = None
            for t in body[i + 1:i + 8] if a else ():
                if (half(t, high, '_4_4_') if half(s, low, '_0_4_') else half(t, low, '_0_4_')) == a: hit = t; break
                if t[0] != 'expr' or any(x[0] == 'assign' and x[2] == a[1] or x[0] == 'call' and not (called(x) or '').startswith('SUB') or x == a[0] and t[1][2] != x for x in walk(t)): break
            if hit: body[body.index(hit, i)] = ('drop',); s = ('expr', ('assign', '=', a[0], a[1]))
            out.append(tuple(self.halves(x) if isinstance(x, list) and s[0] != 'expr' else x for x in s))
        return [s for s in out if s != ('drop',)]

    def without(self, body):
        return [tuple(self.without(x) if isinstance(x, list) and s[0] != 'expr' else x for x in s) for s in body if s != ('drop',)]

    # ---- bookkeeping ----------------------------------------------------------------------------
    def simplify(self, statements):
        out = []
        for s in statements:
            k = s[0]
            if k == 'expr':
                e = s[1]
                name = called(e) or (e[0] == 'assign' and called(e[3])) or ''
                if e[0] == 'assign' and (is_flag(e[2]) or e[1] == '=' and e[2] == strip_cast(e[3])): continue
                if name.startswith('il2cpp_init_metadata') and e[0] == 'assign' and e[3][2][0][0] == 'un':  # returns the resolved value
                    out.append(('expr', ('assign', '=', e[2], e[3][2][0][2]))); continue
                if name.startswith(DROPPED):
                    if e[0] == 'assign' and name.startswith('il2cpp_class_setup') and e[2] != e[3][2][0]: out.append(('expr', ('assign', '=', e[2], e[3][2][0])))
                    continue
                if name.startswith('il2cpp_isinst') and e[0] == 'assign' and not type_global(e[3][2][1]) and any(x[0] == 'num' and x[1].lower() == '0x40' or x[0] == 'arrow' and x[2] in ('element_class', 'field_0x40') for x in walk(e[3][2][1])): continue  # part of an array store check
                if name in RAISE: out.append(('raise', RAISE[name])); continue
                if name.startswith('il2cpp_array_set') and e[0] == 'call':
                    out.append(('expr', ('assign', '=', ('index', ('arrow', strip_cast(e[2][0]), 'm_Items'), e[2][1]), e[2][2]))); continue
            elif k == 'block':
                out += self.simplify(s[1]); continue
            elif k == 'if':
                if any(x[0] == 'call' and x[1] == ('id', 'LOCK') for x in walk(s[2])): continue
                then, other = self.simplify(s[2]), self.simplify(s[3])
                if any(called(x) == 'il2cpp_new_ArrayTypeMismatchException' for x in walk(then)) and not any(x[0] in ('if', 'while', 'dowhile') for x in walk(then)): then = []
                if not then and not other:
                    out += effects(s[1]); continue
                if any(x[0] == 'arrow' and x[2] == 'cctor_finished' for x in walk(s[1])) and len(terms(s[1])) == 1 and not other: continue
                if not then: s, then, other = ('if', ('un', '!', s[1])), other, []
                s = ('if', s[1], then, other)
            elif k == 'while': s = ('while', s[1], self.simplify(s[2]))
            elif k == 'dowhile':
                if any(x[0] == 'call' and x[1] == ('id', 'LOCK') for x in walk(s[1])): continue
                s = ('dowhile', self.simplify(s[1]), s[2])
            elif k == 'for': s = ('for', s[1], s[2], s[3], self.simplify(s[4]))
            elif k == 'switch': s = ('switch', s[1], self.simplify(s[2]))
            elif k == 'try': s = ('try', self.simplify(s[1]), s[2], s[3], self.simplify(s[4]))
            out.append(s)
        return self.unreachable(self.interfaces(out))

    def interfaces(self, statements):
        """An inlined search through the interface table followed by the slow lookup becomes one interface call."""
        out, now = [], {}  # local: what the last lookup before this point found
        for s in statements:
            e = s[1] if s[0] == 'expr' else None
            earlier = dict(now)
            if e and e[0] == 'assign' and (called(strip_cast(e[3])) or '').startswith('il2cpp_interface_lookup'):
                if out and out[-1][0] == 'if' and any(x == ('num', self.count) or x[0] in ('dot', 'arrow') and x[2] == 'field_' + self.count for x in walk(out[-1][1])): out.pop()
                now[e[2]] = args = strip_cast(e[3])[2]
                kind, item = strip_cast(args[1]) if len(args) > 1 else ('',), strip_cast(args[0])
                if kind[0] == 'arrow' and kind[2] == 'klass' and kind[1][0] == 'id' and kind[1][1].endswith('_Method'): now[e[2]] = [args[0], ('generic', kind[1]), args[2]]  # a generic method of an interface
                elif item[0] == 'un' and item[1] == '*': before = next((x for x in walk(item) if x in earlier and earlier[x][1][0] == 'generic'), None); now[e[2]] = earlier[before] if before else args
                self.lookups.setdefault(e[2], []).append(now[e[2]])
                continue
            if now:
                s = rewrite(s, lambda t: self.invoke(t, now))
                for x in walk(s):
                    if x[0] == 'assign': now.pop(x[2], None)
            out.append(s)
        return out

    def invoke(self, t, lookups):
        if t[0] != 'call' or t[1][0] != 'un' or t[1][1] != '*': return t
        f = strip_cast(t[1][2])
        if f[0] == 'arrow' and f[2] == 'methodPtr': x = strip_cast(f[1])
        elif f[0] == 'un' and f[1] == '*': x = strip_cast(f[2])
        else: return t
        if x[0] == 'bin' and x[1] == '+' and x[3] == ('num', '8') and lookups.get(strip_cast(x[2]), ('', ('',)))[1][0] == 'generic':
            x = strip_cast(x[2])
            method = lookups[x][1][1]
            return ('call', ('id', method[1][:-7]), [a for a in t[2] if strip_cast(a) != x] + [method])
        if x not in lookups: return t
        item, kind, slot = lookups[x]
        args = [a for a in t[2] if strip_cast(a) not in (('index', x, ('num', '1')), ('arrow', x, 'method'))]
        def buffer(a): return a[0] == 'un' and a[1] == '&' or a[0] == 'id' and re.match(r'a\w*Stack', a[1])  # room for a returned struct
        head = [args.pop(0)] if len(args) > 1 and strip_cast(args[0]) != strip_cast(item) and (strip_cast(args[1]) == strip_cast(item) or buffer(strip_cast(args[0]))) else []
        return ('call', ('id', 'il2cpp_interface_invoke'), head + [strip_cast(slot), kind] + args)

    def unreachable(self, statements):
        out, dead = [], False
        for s in statements:
            if s[0] in ('label', 'case', 'default'): dead = False
            if not dead: out.append(s)
            elif any(x[0] == 'label' for x in walk(s)): out.append(s); dead = False
            if s[0] in STOPS: dead = True
        return out

    # ---- jumps to a failing check ---------------------------------------------------------------
    def resolve_jumps(self, body):
        targets = {}

        def scan(statements):
            for i, s in enumerate(statements):
                if s[0] == 'label':
                    j = i + 1
                    while j < len(statements) and statements[j][0] == 'label': j += 1
                    if j < len(statements) and (statements[j][0] == 'raise' or statements[j] == ('return', None)): targets[s[1]] = statements[j]
                for x in s[1:]:
                    if isinstance(x, list): scan(x)
        scan(body)
        return self.unreachable(rewrite(body, lambda t: targets[t[1]] if t[0] == 'goto' and t[1] in targets else t))

    def circles(self, body):
        """A jump back to an earlier statement of the same block is a loop."""
        jumps = {}
        for x in walk(body):
            if x[0] == 'goto': jumps[x[1]] = jumps.get(x[1], 0) + 1

        def again(statements, label):
            """The jumps to the start of the loop as 'continue', None when one of them is in an inner loop."""
            out = []
            for s in statements:
                if s == ('goto', label): s = ('continue',)
                elif s[0] in ('while', 'dowhile', 'for', 'switch'):
                    if any(x == ('goto', label) for x in walk(s)): return None
                else:
                    rows = [again(x, label) if isinstance(x, list) else x for x in s]
                    if any(r is None and x is not None for r, x in zip(rows, s)): return None
                    s = tuple(rows)
                out.append(s)
            return out

        def visit(statements):
            out = [tuple(visit(x) if isinstance(x, list) else x for x in s) for s in statements]
            i = 0
            while i < len(out):
                if out[i][0] == 'goto':  # over code that nobody reaches
                    j = next((j for j in range(i + 1, len(out)) if any(x[0] == 'label' for x in walk(out[j]))), None)
                    if j is not None and out[j] == ('label', out[i][1]) and not any(x[0] in ('case', 'default') for x in out[i:j]): jumps[out[i][1]] -= 1; del out[i:j]
                i += 1
            i = 0
            while i < len(out):
                s = out[i]
                i += 1
                if s[0] != 'label' or not jumps.get(s[1]): continue
                j = next((j for j in range(len(out) - 1, i - 1, -1) if out[j] == ('goto', s[1])), None)
                if j is None or self.breaks(out[i:j]) or self.continues(out[i:j]) or any(x[0] in ('case', 'default') for x in out[i:j]): continue
                n = sum(x == ('goto', s[1]) for y in out[i:j + 1] for x in walk(y))
                inner = again(out[i:j], s[1])
                if not inner: continue
                out[i:j + 1] = [('while', ('num', '1'), inner)]
                jumps[s[1]] -= n
                if not jumps[s[1]]: del out[i - 1]  # else others still jump to the start of the loop
            return out
        return visit(body)

    def drop_labels(self, body):
        used = {x[1] for x in walk(body) if x[0] == 'goto'}

        def clean(statements):
            out = []
            for s in statements:
                if s[0] == 'label' and s[1] not in used: continue
                out.append(tuple(clean(x) if isinstance(x, list) else x for x in s))
            return out
        return clean(body)

    # ---- null and bounds checks -----------------------------------------------------------------
    def droppable(self, c, kind, positive=True):
        if c[0] == 'un' and c[1] == '!': return self.droppable(c[2], kind, not positive)
        return null_test(c, positive) if kind == 'null' else bounds_test(c, positive)

    def settle(self, statements, tail):
        """Rewrites a list whose end falls into 'tail' (a raise kind or None) so that checks C# does itself disappear."""
        s = self.unreachable(list(statements))
        if s and s[-1][0] == 'raise': tail = s.pop()[1]
        out = []
        for i, x in enumerate(s):
            last = i == len(s) - 1
            follow = tail if last else s[i + 1][1] if s[i + 1][0] == 'raise' else None
            out += self.settle_one(x, follow, last)
        if tail and (not out or self.falls(out[-1])): out.append(('raise', tail))
        return self.unreachable(out)

    def falls(self, s):
        """Can execution continue after this statement?"""
        if s[0] in STOPS or s[0] == 'expr' and s[1][0] == 'call' and called(s[1]) == 'il2cpp_rethrow': return False
        if s[0] == 'if': return not s[3] or not s[2] or self.falls(s[2][-1]) or self.falls(s[3][-1])
        if s[0] == 'try': return not s[1] or not s[4] or self.falls(s[1][-1]) or self.falls(s[4][-1])
        if s[0] == 'while' and s[1] in ALWAYS or s[0] == 'dowhile' and s[2] in ALWAYS: return self.breaks(s[2] if s[0] == 'while' else s[1])
        return True

    def continues(self, body):
        return any(s[0] == 'continue' or s[0] == 'if' and (self.continues(s[2]) or self.continues(s[3])) or s[0] == 'switch' and self.continues(s[2]) or s[0] == 'try' and (self.continues(s[1]) or self.continues(s[4])) for s in body)

    def breaks(self, body):
        for s in body:
            if s[0] == 'break': return True
            if s[0] == 'if' and (self.breaks(s[2]) or self.breaks(s[3])) or s[0] == 'try' and (self.breaks(s[1]) or self.breaks(s[4])): return True
        return False

    def hoisted(self, s):
        """'if (a || (v = 1, b)) { v = 0; ...' sets v before the test: the branch that skips the assignment overwrites it."""
        first = next((x[1] for x in s[2][:1] if x[0] == 'expr' and x[1][0] == 'assign' and x[1][1] == '='), None)
        moved = []

        def visit(c):
            if c[0] == 'bin' and c[1] == '||': return c[:2] + (visit(c[2]), visit(c[3]))
            if c[0] == 'comma' and len(c[1]) == 2 and c[1][0][0] == 'assign' and c[1][0][1] == '=' and c[1][0][2] == first[2] and strip_cast(c[1][0][3])[0] in ('num', 'id') and strip_cast(c[1][0][3])[1] in ('true', 'false', '0', '1'):
                moved.append(('expr', c[1][0]))
                return c[1][1]
            return c
        if not first or first[2][0] != 'id' or any(x == first[2] for x in walk(first[3])): return [s]
        c = visit(s[1])
        if len(moved) != 1 or any(x == first[2] for x in walk(c)): return [s]
        return moved + [('if', c) + tuple(s[2:])]

    def settle_one(self, s, tail, last):
        if s[0] == 'if':
            then, other = self.settle(s[2], tail), self.settle(s[3], tail) if s[3] or tail else []
            if other and other[0][0] == 'raise': return self.checked(s[1], then, other[0][1], True)
            if then and then[0][0] == 'raise': return self.checked(s[1], other, then[0][1], False)
            return self.hoisted(('if', s[1], then, other))
        if s[0] in ('while', 'dowhile', 'for'):
            at = {'while': 2, 'dowhile': 1, 'for': 4}[s[0]]
            body = self.swap_breaks(s[at], tail) if tail else s[at]
            s = list(s)
            s[at] = self.settle(body, None)
            condition = {'while': 1, 'dowhile': 2, 'for': 2}[s[0]]
            if tail and s[condition] and s[0] != 'for' and not (s[0] == 'dowhile' and self.continues(s[at])):
                chain = steps(s[condition], True)
                if any(w == 'test' and self.droppable(x, tail) for w, x in chain):  # leaving this loop means failing
                    guard = self.checked(s[condition], [], tail, True)
                    s[condition] = ('num', '1')
                    s[at] = guard + s[at] if s[0] == 'while' else s[at] + guard
            return [tuple(s)]
        if s[0] == 'switch': return [('switch', s[1], self.settle_cases(s[2]))]
        if s[0] == 'try': return [('try', self.settle(s[1], None), s[2], s[3], self.settle(s[4], None))]
        return [s]

    def settle_cases(self, statements):
        groups, now = [], []
        for x in statements:
            if x[0] in ('case', 'default') and now and now[-1][0] not in ('case', 'default'): groups.append(now); now = []
            now.append(x)
        groups.append(now)
        out = []
        for g in groups:
            n = 0
            while n < len(g) and g[n][0] in ('case', 'default'): n += 1
            out += g[:n] + self.settle(g[n:], None)
        return out

    def swap_breaks(self, body, kind):
        """After this loop comes a failing check, so leaving the loop means failing."""
        out = []
        for s in body:
            if s[0] == 'break': s = ('raise', kind)
            elif s[0] == 'if': s = ('if', s[1], self.swap_breaks(s[2], kind), self.swap_breaks(s[3], kind))
            elif s[0] == 'block': s = ('block', self.swap_breaks(s[1], kind))
            out.append(s)
        return out

    def checked(self, condition, body, kind, positive):
        """'if (condition) body else raise': keeps only the parts C# does not check by itself."""
        out, chain = [], steps(condition, positive)
        for i, (what, x) in enumerate(chain):
            if what == 'do': out.append(('expr', x))
            elif self.droppable(x, kind, positive) or self.droppable(x, 'null' if kind == 'index' else 'index', positive) and i + 1 < len(chain): out += effects(x)
            else:
                rest = body
                if i + 1 < len(chain):
                    left = None
                    for w, y in reversed(chain[i + 1:]):
                        if left is None: left = y if w == 'test' else ('comma', [y, ('num', '1' if positive else '0')])
                        elif w == 'do': left = ('comma', [y, *(left[1] if left[0] == 'comma' else [left])])
                        else: left = ('bin', '&&' if positive else '||', y, left)
                    rest = self.checked(left, body, kind, positive)
                return out + ([('if', x, rest, [('raise', kind)])] if positive else [('if', x, [('raise', kind)], []), *rest])
        return out + body
