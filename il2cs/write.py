"""Prints a lifted function as C#."""
import math
import os
import re
import struct
from .flow import everything, lists, nodes
from .lift import BOOL, DOUBLE, FLOAT, INT, OBJECT, STRING, UINT, Failure, bare, same, strip_numbers
from .lower import N, Unsupported
from .tidy import degrees, times
from .names import CHAR, dotted, legal
from .outline import OPERATORS, Outline, quote, short_float
from .tidy import LEAVE, negate

PUBLIC = {  # the public members of Unity and .NET that do nothing but call these private ones
    ('UnityEngine.Renderer', 'GetMaterial'): ('get', 'material'), ('UnityEngine.Renderer', 'SetMaterial'): ('set', 'material'), ('UnityEngine.Renderer', 'GetSharedMaterial'): ('get', 'sharedMaterial'),
    ('UnityEngine.Renderer', 'GetMaterialArray'): ('get', 'materials'), ('UnityEngine.Renderer', 'SetMaterialArray'): ('set', 'materials'), ('UnityEngine.Renderer', 'GetSharedMaterialArray'): ('get', 'sharedMaterials'),
    ('UnityEngine.Transform', 'set_parentInternal'): ('call', 'SetParent'), ('UnityEngine.Material', 'SetTextureImpl'): ('call', 'SetTexture'), ('UnityEngine.Material', 'SetFloatImpl'): ('call', 'SetFloat'),
    ('UnityEngine.Input', 'GetKeyInt'): ('call', 'GetKey'), ('UnityEngine.Input', 'GetKeyDownInt'): ('call', 'GetKeyDown'), ('UnityEngine.Input', 'GetKeyUpInt'): ('call', 'GetKeyUp'),
    ('UnityEngine.RenderTexture', 'SetActive'): ('set', 'active'), ('UnityEngine.GameObject', 'Internal_AddComponentWithType'): ('call', 'AddComponent'),
    ('UnityEngine.Quaternion', 'Internal_FromEulerRad'): ('call', 'EulerRotation'), ('UnityEngine.Quaternion', 'Internal_ToAxisAngleRad'): ('on', 'ToAxisAngle'),
    ('UnityEngine.RenderTexture', 'GetActive'): ('get', 'active'), ('UnityEngine.Renderer', 'Internal_GetPropertyBlock'): ('call', 'GetPropertyBlock'),
    ('UnityEngine.Renderer', 'Internal_SetPropertyBlock'): ('call', 'SetPropertyBlock'), ('UnityEngine.MaterialPropertyBlock', 'SetTextureImpl'): ('call', 'SetTexture'),
    ('UnityEngine.Mesh', 'SetBoneWeightsImpl'): ('set', 'boneWeights'), ('UnityEngine.AudioSettings', 'GetSampleRate'): ('get', 'outputSampleRate'),
    ('System.Collections.Generic.List', 'AddWithResize'): ('call', 'Add'), ('System.Array', 'InternalArray__ICollection_get_Count'): ('get', 'Length'),
    ('System.AppDomain', 'getCurDomain'): ('get', 'CurrentDomain')}
LEVEL = {'*': 80, '/': 80, '%': 80, '+': 75, '-': 75, '<<': 70, '>>': 70, '<': 65, '>': 65, '<=': 65, '>=': 65, '==': 60, '!=': 60, '&': 55, '^': 50, '|': 45, '&&': 40, '||': 35}
WIDER = {4: (6, 8, 10, 12, 13), 5: (6, 7, 8, 9, 10, 11, 12, 13), 6: (8, 10, 12, 13), 7: (8, 9, 10, 11, 12, 13), 8: (10, 12, 13), 9: (10, 11, 12, 13), 10: (12, 13), 11: (12, 13), 12: (13,), 3: (7, 8, 9, 10, 11, 12, 13)}
MATHF = {'sinf': 'Sin', 'cosf': 'Cos', 'tanf': 'Tan', 'asinf': 'Asin', 'acosf': 'Acos', 'atanf': 'Atan', 'atan2f': 'Atan2', 'sqrtf': 'Sqrt', 'powf': 'Pow', 'logf': 'Log', 'log10f': 'Log10', 'expf': 'Exp', 'floorf': 'Floor', 'ceilf': 'Ceil'}
MATH = {'sqrt': 'Sqrt', 'sin': 'Sin', 'cos': 'Cos', 'tan': 'Tan', 'pow': 'Pow', 'floor': 'Floor', 'ceil': 'Ceiling', 'log': 'Log', 'log10': 'Log10', 'exp': 'Exp', 'atan2': 'Atan2', 'atan': 'Atan', 'acos': 'Acos', 'asin': 'Asin'}
FAULT = {'null': 'System.NullReferenceException', 'index': 'System.IndexOutOfRangeException'}
SHORT = {2: 'flag', 3: 'c', 8: 'num', 9: 'num', 10: 'num', 11: 'num', 12: 'num', 13: 'num', 14: 'text', 28: 'obj', 5: 'b', 4: 'b', 6: 'num', 7: 'num', 24: 'ptr', 25: 'ptr'}


STRIPPED = bool(os.environ.get('IL2CS_STRIPPED'))  # only what is left of the libraries in the game, for compiling against that
OPEN = bool(os.environ.get('IL2CS_OPEN'))  # print private fields of libraries anyway, to see what is left


class Writer:
    def __init__(self, lift):
        self.l, self.w, self.names = lift, lift.w, lift.names
        self.reach, self.inits, self.secret = set(), [], {}
        self.never = []  # casts that cannot work
        self.inside, t = [], lift.sig.owner[1] if lift.sig.owner[0] == 'def' else None
        while t is not None: self.inside.append(t); t = self.w.p.outer(t)
        self.outline = Outline(lift.w.p)
        self.local, self.taken, self.declared, self.catching = {}, {n for _, n, _ in lift.param.values()} | {'this', 'ex', 'ex2'}, set(), []
        self.byref = {n for _, n, m in lift.param.values() if m}

    # ---- text of whole bodies -------------------------------------------------------------------
    def body(self, pad):
        statements = self.l.body
        if any(s.k == 'goto' for s in everything(statements)): statements = self.reachable_labels(statements)
        start, chain = '', next((i for i, s in enumerate(statements) if s.k == 'chain'), None)
        first, own = statements[:chain], False
        if chain is not None:
            sig, args = statements[chain].v, statements[chain].a[1:]
            own = sig.owner == self.l.sig.owner
            if any(n.k == 'cell' and not n.v.var.param for x in args for n in nodes(x)): raise Failure('constructor call with locals')
            if args or own: start = ' : %s(%s)' % ('this' if own else 'base', ', '.join(self.arguments(sig, args)))
            else: self.met(sig.index, sig.owner, True)
            statements = statements[:chain] + statements[chain + 1:]
        self.place_locals(statements)
        if not own and not self.top: self.initialisers(first)
        lines = self.block(statements, pad + '    ', self.top)
        return start, lines

    def initialisers(self, statements):
        """The statements at the start of a constructor that can stand at the declaration of a field instead: [(field, text)]."""
        l, m = self.l, self.w.m
        if l.sig.name not in ('.ctor', '.cctor') or self.w.is_value(l.sig.owner) and l.sig.name == '.ctor' or l.sig.owner[0] != 'def': return
        t, before, rows = m.types[l.sig.owner[1]], -1, []
        order = {m.string(m.fields[f].name): f for f in range(t.fieldStart, t.fieldStart + t.fieldCount)}
        for s in statements:
            if s.k != 'set' or s.a[0].k not in ('load', 'cell') or any(n.k in ('cell', 'caught') for n in nodes(s.a[1])): break
            root, steps, _ = l.place(s.a[0])
            if len(steps) != 1 or steps[0][0] != 'f' or steps[0][2][:2] != l.sig.owner[:2] or steps[0][1] not in order or steps[0][1] in (r[0] for r in rows): break
            fixed = all(n.k in ('num', 'null', 'zero', 'text', 'typed', 'cast', 'conv', 'make', 'un') for n in nodes(s.a[1]))  # the compiler stores fixed values in any order
            if not fixed and order[steps[0][1]] <= before or isinstance(root, tuple) != l.sig.static: break
            text = self.assignment(s)
            if text.count('; ') or ' = ' not in text or not text.split(' = ', 1)[0].endswith(self.member(steps[0][2], steps[0][1])): break
            if not fixed: before = order[steps[0][1]]
            rows.append((steps[0][1], text.split(' = ', 1)[1]))
        self.inits = rows

    # ---- who may use what -----------------------------------------------------------------------
    def allowed(self, owner, access, own):
        """Could the class being written use this member of another class as it is declared?"""
        if access in (3, 5, 6) or owner in self.inside: return True
        return own and access in (2, 4) and any(t[0] == 'def' and t[1] == owner for x in self.inside for t in self.w.ancestry(('def', x, ())))

    def met(self, index, owner, own=False):
        x = self.w.m.methods[index]
        if not self.allowed(x.declaring, x.flags & 7, own): self.reach.add(index)

    def used(self, owner, name, own):
        """Notes the use of a field, or of the property around it."""
        if owner[0] != 'def': return
        m = self.w.m
        t = m.types[owner[1]]
        inner = re.fullmatch(r'<(.+)>k__BackingField', name)
        if inner:
            for a in self.w.ancestry(owner):
                if a[0] != 'def': continue
                t = m.types[a[1]]
                for x in m.properties[t.propertyStart:t.propertyStart + t.propertyCount] if t.propertyCount else ():
                    if m.string(x.name) == inner[1]:
                        for i in (x.getter, x.setter):
                            if i >= 0: self.met(t.methodStart + i, a, own)
                        return
            return
        for a in self.w.ancestry(owner):  # the nearest class that has it
            if a[0] != 'def': continue
            t = m.types[a[1]]
            for f in range(t.fieldStart, t.fieldStart + t.fieldCount):
                if m.string(m.fields[f].name) == name:
                    if not self.allowed(a[1], self.w.p.type(m.fields[f].type).attrs & 7, own): self.reach.add((a[1], name))
                    return

    def reachable_labels(self, statements):
        """C# cannot jump into a block, so blocks around such labels are flattened into jumps."""
        def has(body, label): return any(s.k == 'label' and s.v == label for s in everything(body))

        def outside(body, inside):
            """Labels used from where they are not visible."""
            here = {s.v for s in body if s.k == 'label'} | inside
            out = set()
            for s in body:
                if s.k == 'goto' and s.v not in here: out.add(s.v)
                for x in lists(s): out |= outside(x, here)
            return out
        self.fresh = 0
        for _ in range(200):
            bad = outside(statements, set())
            if not bad: return statements
            label = min(bad)

            def fix(body):
                """Flattens, in the innermost list that contains both, the statement around the label."""
                for i, s in enumerate(body):
                    if any(has(x, label) for x in lists(s)):
                        for k, x in enumerate(lists(s)):
                            if has(x, label) and self.only_inside(x, label, statements):
                                new = fix(x)
                                v = list(s.v) if isinstance(s.v, tuple) else None
                                if v is not None: v[k] = new; s.v = tuple(v)
                                else: s.v = new
                                return body
                        return body[:i] + self.flat(s) + body[i + 1:]
                raise Failure('jump target')
            statements = fix(statements)
        raise Failure('too many jumps')

    def only_inside(self, body, label, whole):
        return sum(s.k == 'goto' and s.v == label for s in everything(body)) == sum(s.k == 'goto' and s.v == label for s in everything(whole))

    def flat(self, s):
        self.fresh += 1
        n = self.fresh
        jump, mark = lambda x: N('goto', [], x), lambda x: N('label', [], x)
        test = lambda c, x: N('if', [negate(self.l, c)], ([jump(x)], []))
        end, top, step = 'end_%d' % n, 'top_%d' % n, 'next_%d' % n

        def redirect(body, leave, again):
            out = []
            for x in body:
                if x.k == 'break' and leave: x = jump(leave)
                elif x.k == 'continue' and again: x = jump(again)
                elif x.k in ('if', 'try'): x = N(x.k, x.a, tuple(redirect(y, leave, again) for y in x.v), x.c)
                elif x.k == 'switch': x = N('switch', x.a, redirect(x.v, None, again))
                out.append(x)
            return out
        if s.k == 'foreach': raise Failure('jump into a loop')
        if s.k == 'try': raise Failure('jump into a try block')
        if s.k == 'if':
            then, other = s.v
            if not other: return [test(s.a[0], end), *then, mark(end)]
            return [test(s.a[0], top), *then, jump(end), mark(top), *other, mark(end)]
        if s.k == 'while': return [mark(top), *([] if s.a[0].k == 'num' and s.a[0].v else [test(s.a[0], end)]), *redirect(s.v, end, top), jump(top), mark(end)]
        if s.k == 'dowhile': return [mark(top), *redirect(s.v, end, step), mark(step), N('if', s.a, ([jump(top)], [])), mark(end)]
        if s.k == 'for': return [*([s.c] if s.c and hasattr(s.c, 'k') else []), mark(top), test(s.a[0], end), *redirect(s.v[1], end, step), mark(step), *s.v[0], jump(top), mark(end)]
        if s.k == 'switch':
            out, body, fall = [], [], True
            for i, x in enumerate(s.v):
                if x.k in ('case', 'default'):
                    name = 'case_%d_%d' % (n, i)
                    body.append(mark(name))
                    if x.k == 'case': out.append(N('if', [N('bin', [s.a[0], x.a[0]], '==', 'bool')], ([jump(name)], [])))
                    else: fall = name
                else: body += redirect([x], end, None)
            return out + [jump(end if fall is True else fall)] + body + [mark(end)]
        return s.v

    # ---- locals ---------------------------------------------------------------------------------
    def place_locals(self, statements):
        """Decides where each local is declared: at its first assignment if that comes before every use, else at the top."""
        homes, first = {}, {}
        jumps = any(s.k in ('goto', 'label') for s in everything(statements))

        def note(v, path):
            if v.param: return
            if v not in homes: homes[v] = path
            else:
                a, n = homes[v], 0
                while n < len(a) and n < len(path) and a[n][0] is path[n][0]: n += 1
                homes[v] = a[:n]

        def visit(body, path):
            for i, s in enumerate(body):
                here = path + [(body, i)]
                if s.k == 'for' and hasattr(s.c, 'k'):
                    for x in s.c.a:
                        for n in nodes(x):
                            if n.k == 'cell': note(n.v.var, here + [(s, 0)] if n is s.c.a[0] else here)
                if s.k == 'foreach': note(s.c.v.var, here + [(s, 0)])
                for x in s.a:
                    for n in nodes(x):
                        if n.k == 'cell': note(n.v.var, here + ([(s, 0)] if s.k == 'for' else []))
                for x in lists(s): visit(x, here + ([(s, 0)] if s.k in ('for', 'foreach') else []))
        visit(statements, [])
        self.at, self.top, self.loops = {}, [], set()
        for v, path in homes.items():
            if path and hasattr(path[-1][0], 'k'):  # lives in the head of a for loop
                loop = path[-1][0]
                if (loop.c if loop.k == 'foreach' else loop.c.a[0]).v.var is v: self.loops.add(v); continue
                path = path[:-1]
            body = path[-1][0] if path else statements
            target = None
            for s in body:
                if any(n.k == 'cell' and n.v.var is v for y in everything([s]) for x in y.a + (y.c.a if y.k == 'for' and hasattr(y.c, 'k') else []) for n in nodes(x)):
                    if s.k == 'set' and s.a[0].k == 'cell' and s.a[0].v.var is v and s.a[0].v.size == v.size and not any(n.k == 'cell' and n.v.var is v for n in nodes(s.a[1])): target = s
                    break
            if target is not None and not jumps: self.at[id(target)] = v
            else: self.top.append(v)
        for v in self.top + list(self.at.values()): self.name(v)
        for s in everything(statements):
            if s.k == 'foreach' and s.c.v.var not in self.loops: raise Failure('loop variable used after its loop')

    def name(self, v):
        try: return self._name(v)
        except Unsupported as e:
            if self.w.lenient is None: raise
            if v not in self.local:
                self.w.lenient.append('%s %s' % (e, getattr(e, 'detail', '')[:400]))
                self.local[v] = 'UNKNOWN%d' % len(self.local)
            return self.local[v]

    def _name(self, v):
        if v.param:
            if v.param in self.l.param: return self.l.param[v.param][1]
            raise Failure('value from an unnamed parameter')
        if v not in self.local:
            t = v.type
            if t is None: raise Failure('local of unknown type', '%s+%d:%d\n      %s' % (v.store, v.lo, v.size, '\n      '.join(repr(s)[:300] for s in everything(self.l.body) if any(n.k == 'cell' and n.v.var is v for x in s.a for n in nodes(x)))))
            if not any(a.define for a in v.accesses) and not getattr(v, 'made', False): raise Failure('value that was never set: ' + re.sub(r'[0-9a-f]+$', '', v.store), '%s+%d:%d %s' % (v.store, v.lo, v.size, [repr(s)[:200] for s in everything(self.l.body) if any(n.k == 'cell' and n.v.var is v for x in s.a for n in nodes(x))][:3]))
            many = False
            while t[0] in ('ptr', 'array', 'marray'): many, t = many or t[0] != 'ptr', t[1]
            if t[0] in ('statics', 'class'): raise Failure('class data kept in a local')
            base = SHORT.get(t[1]) if t[0] == 'prim' else t[1] if t[0] == 'var' else self.w.p.simple_name(t[1])
            base = re.sub(r'^I(?=[A-Z][a-z])', '', base or 'value')
            base = re.sub(r'^([A-Z]+)(?=[A-Z][a-z]|$)|^[A-Z]', lambda m: m[0].lower(), base).lstrip('_') or 'value'
            if many: base += 's'
            text, n = base, 2
            while text in self.taken or legal(text)[0] == '@': text, n = '%s%d' % (base, n), n + 1
            self.taken.add(text)
            self.local[v] = text
        return self.local[v]

    # ---- statements -----------------------------------------------------------------------------
    def block(self, statements, pad, declare=()):
        out = []
        for v in declare:
            t = v.type
            if t[0] == 'ptr':  # points somewhere harmless until it is set
                spare = self.scratch(t[1])
                out.append('%s%s %s = default;' % (pad, self.names.type(t[1]), spare))
                out.append('%sref %s %s = ref %s;' % (pad, self.names.type(t[1]), self.name(v), spare))
                continue
            out.append('%s%s %s = default;' % (pad, self.names.type(t), self.name(v)))
        for i, s in enumerate(statements):
            try: out += self.statement(s, pad, i == len(statements) - 1)
            except Unsupported as e:
                if not getattr(e, 'detail', ''): e.detail = repr(s)[:700]
                if self.w.lenient is None: raise
                self.w.lenient.append('%s %s' % (e, e.detail[:400]))
                out.append(pad + '/* ????? %s */' % str(e).replace('*/', ''))
        return out

    def braces(self, body, pad):
        return [pad + '{'] + self.block(body, pad + '    ') + [pad + '}']

    def statement(self, s, pad, last=False):
        k = s.k
        if k == 'set':
            text = self.assignment(s)
            steps = self.l.place(s.a[0])[1] if s.a[0].k in ('cell', 'load') else []
            return [pad + x + ';' for x in (text.split('; ') if any(self.apart(steps, i) for i in range(len(steps))) else [text])]
        if k == 'do':
            n = s.a[0]
            if n.k == 'call' and self.l.sig.name == 'Finalize' and not self.l.sig.static and self.l.target(n)[0].name == 'Finalize': return []  # a destructor does that by itself
            text = self.value(n)[0]
            if n.k == 'throw': return [pad + text + ';']
            if not (n.k in ('call', 'new', 'exchange', 'event') and (text.endswith(')') or ' += ' in text or ' -= ' in text or ' = ' in text)): text = '_ = ' + text
            return [pad + text + ';']
        if k == 'if':
            out = ['%sif (%s)' % (pad, self.condition(s.a[0]))] + self.braces(s.v[0], pad)
            other = s.v[1]
            if len(other) == 1 and other[0].k == 'if':
                rest = self.statement(other[0], pad)
                return out + [pad + 'else ' + rest[0].lstrip()] + rest[1:]
            return out + ([pad + 'else'] + self.braces(other, pad) if other else [])
        if k == 'while': return ['%swhile (%s)' % (pad, self.condition(s.a[0]))] + self.braces(s.v, pad)
        if k == 'dowhile': return [pad + 'do'] + self.braces(s.v, pad) + ['%swhile (%s);' % (pad, self.condition(s.a[0]))]
        if k == 'for':
            first = self.assignment(s.c) if hasattr(s.c, 'k') else ''
            if first and s.c.a[0].v.var in self.loops: first = '%s %s' % (self.names.type(s.c.a[0].v.var.type), first)
            return ['%sfor (%s; %s; %s)' % (pad, first, self.condition(s.a[0]), ', '.join(self.assignment(x) if x.k == 'set' else self.value(x.a[0])[0] for x in s.v[0]))] + self.braces(s.v[1], pad)
        if k == 'foreach': return ['%sforeach (%s %s in %s)' % (pad, self.names.type(s.c.v.var.type), self.name(s.c.v.var), self.value(s.a[0])[0])] + self.braces(s.v, pad)
        if k == 'switch': return self.switch(s, pad)
        if k == 'try':
            if s.c == 'finally': return [pad + 'try'] + self.braces(s.v[0], pad) + [pad + 'finally'] + self.braces(s.v[1], pad)
            used = any(n.k == 'caught' for y in everything(s.v[1]) for x in y.a for n in nodes(x))
            self.catching.append('ex' if not self.catching else 'ex%d' % (len(self.catching) + 1))
            code = self.braces(s.v[1], pad)
            name = self.catching.pop()
            if s.c == ('prim', 28) and not used: return [pad + 'try'] + self.braces(s.v[0], pad) + [pad + 'catch'] + code
            return [pad + 'try'] + self.braces(s.v[0], pad) + ['%scatch (%s%s)' % (pad, self.names.type(s.c) if s.c != ('prim', 28) else 'System.Exception', ' ' + name if used else '')] + code
        if k == 'return':
            r = self.l.sig.returns
            if not s.a or r == ('prim', 1): return [pad + 'return;']
            if self.l.sig.ref: return ['%sreturn ref %s;' % (pad, self.reference(s.a[0], r[1] if r[0] == 'ptr' else r))]
            return ['%sreturn %s;' % (pad, self.give(s.a[0], r))]
        if k == 'throw': return ['%sthrow %s;' % (pad, self.give(s.a[0], ('def', self.w.by_name['System.Exception`0'], ())))]
        if k == 'rethrow': return [pad + 'throw;']
        if k == 'fault': return ['%sthrow new %s();' % (pad, FAULT.get(s.v, 'System.' + s.v))]
        if k == 'badcast': return ['%sthrow new System.InvalidCastException();' % pad]
        if k == 'goto': return ['%sgoto %s;' % (pad, self.label(s.v))]
        if k == 'label': return ['%s%s:%s' % (pad[4:], self.label(s.v), ';' if last else '')]
        if k in ('break', 'continue'): return [pad + k + ';']
        raise Failure('statement ' + k)

    def label(self, name): return re.sub(r'^code_r0x0*', 'at_', name)

    def switch(self, s, pad):
        t = self.l.typ(s.a[0])
        out, group = ['%sswitch (%s)' % (pad, self.value(s.a[0])[0]), pad + '{'], []
        inner = pad + '    '

        def close(body, more):
            if not body: return []
            text = self.block(body, inner + '    ')
            tail = body[-1]
            if not self.leaves(tail):
                if more: text.append(inner + '    goto ' + more + ';')
                else: text.append(inner + '    break;')
            return text
        for i, x in enumerate(s.v):
            if x.k in ('case', 'default'):
                title = 'default' if x.k == 'default' else 'case ' + self.give(x.a[0], t)
                out += close(group, title)
                group = []
                out.append('%s%s:' % (inner, title))
            else: group.append(x)
        out += close(group, None) or ([inner + '    break;'] if s.v and s.v[-1].k in ('case', 'default') else [])
        return out + [pad + '}']

    def leaves(self, s):
        if s.k in LEAVE: return True
        if s.k in ('if', 'try'): return bool(s.v[0] and s.v[1]) and self.leaves(s.v[0][-1]) and self.leaves(s.v[1][-1])
        return s.k == 'while' and s.a[0].k == 'num' and bool(s.a[0].v) and not any(x.k == 'break' for x in everything(s.v))

    def assignment(self, s):
        target, value = s.a
        t = self.l.typ(target)
        v = target.v.var if target.k == 'cell' else None
        if id(s) in self.at and self.at[id(s)] is v:
            if v.type[0] == 'ptr': return 'ref %s %s = ref %s' % (self.names.type(v.type[1]), self.name(v), self.reference(value))
            text = self.give(value, t)
            return '%s %s = %s' % (self.names.type(v.type), self.name(v), text)
        if t and t[0] == 'ptr' and v is not None and v.type[0] == 'ptr' and v.param is None: return '%s = ref %s' % (self.name(v), self.reference(value))
        root, steps, _ = self.l.place(target)
        if any(self.apart(steps, i) for i in range(len(steps))): return self.put(root, steps, self.give(value, t))
        place = self.place(target, True)[0]
        x = value.a[0] if value.k == 'cast' and value.a[0].k == 'bin' else value
        if x.k == 'bin' and x.v in ('+', '-', '*', '/', '|', '&') and same(x.a[0], target) and self.l.typ(x) == t:
            if x.v in '+-' and x.a[1].k == 'num' and x.a[1].v == 1 and t not in (FLOAT, DOUBLE): return place + x.v * 2
            return '%s %s= %s' % (place, x.v, self.give(x.a[1], self.l.typ(x)))
        return '%s = %s' % (place, self.give(value, t))

    def apart(self, steps, i):
        """Is this step of a place one that can only be set as a whole, through a property or by the name of the field?"""
        x = steps[i]
        if x[0] != 'f': return False
        if i == len(steps) - 1: return self.hidden(x[2], x[1], True) and not OPEN
        return steps[i + 1][0] == 'f' and (x[1].endswith('k__BackingField') or self.closed(x[2], x[1])) and not OPEN and self.w.is_value(self.kind(x[2], x[1])[0])

    def put(self, root, steps, value):
        """Sets a place with the help of copies of the structs on the way."""
        at = next((i for i in range(len(steps)) if self.apart(steps, i)), None)
        if at is None: return '%s = %s' % (self.print_place(root, steps, True)[0], value)
        if at == len(steps) - 1: return self.store(root, steps, value)
        kind = self.kind(steps[at][2], steps[at][1])[0]
        whole, name = self.print_place(root, steps[:at + 1])[0], self.scratch(kind)
        inner = self.put(name, steps[at + 1:], value)
        last = self.store(root, steps[:at + 1], name) if self.hidden(steps[at][2], steps[at][1], True) else '%s = %s' % (self.print_place(root, steps[:at + 1], True)[0], name)
        return '%s %s = %s; %s; %s' % (self.names.type(kind), name, whole, inner, last)

    def store(self, root, steps, value):
        """Sets a field that only its library can name."""
        owner, field = steps[-1][2], steps[-1][1]
        kind, static = self.kind(owner, field)
        if static: return 'Il2cs.Private.Set<%s>(typeof(%s), "%s", %s)' % (self.names.type(kind), self.names.type(owner), field, value)
        text = self.wrap(self.print_place(root, steps[:-1]), 100) if steps[:-1] or isinstance(root, N) else root if isinstance(root, str) else self.name(root)
        name = self.names.method(owner, field, True)
        if name: return '%s.%s(%s)' % (text, name, value)
        if self.w.is_value(owner): return 'Il2cs.Private.Set<%s, %s>(ref %s, "%s", %s)' % (self.names.type(owner), self.names.type(kind), text, field, value)
        return 'Il2cs.Private.Set<%s>(%s, "%s", %s)' % (self.names.type(kind), text, field, value)

    def scratch(self, t):
        base = re.sub(r'^[A-Z]+(?=[A-Z][a-z]|$)|^[A-Z]', lambda m: m[0].lower(), self.w.p.simple_name(t[1])) if t[0] == 'def' else 'value'
        text, n = base, 2
        while text in self.taken or legal(text)[0] == '@': text, n = '%s%d' % (base, n), n + 1
        self.taken.add(text)
        return text

    # ---- expressions ----------------------------------------------------------------------------
    def condition(self, n): return self.give(n, BOOL)

    def wrap(self, pair, level): return pair[0] if pair[1] >= level else '(%s)' % pair[0]

    def give(self, n, want, level=0):
        """Text of a value where a certain type is needed, with whatever conversion keeps its meaning."""
        return self.wrap(self.convert(n, want), level)

    def convert(self, n, want):
        w = self.w
        if n.k == 'typed' and want == BOOL and n.a[0].k in ('num', 'null', 'zero'): return self.constant(N('num', [], n.a[0].k == 'num' and bool(n.a[0].v)), BOOL)
        if n.k == 'typed' and n.a[0].k == 'num' and want and w.primitive(n.v) in (12, 13) and w.primitive(want) not in (None, 2, 12, 13):  # the bits of a fraction
            size, x = w.size(n.v), n.a[0].v
            if w.size(want) != size and x: raise Failure('bits of another size')
            return self.constant(N('num', [], int.from_bytes(struct.pack('<f' if size == 4 else '<d', x), 'little') if isinstance(x, float) else x), want)
        if n.k == 'typed': return self.convert(n.a[0], want if want and (w.is_reference(want) or n.a[0].k == 'null' or w.is_enum(want)) else n.v)
        if n.k == 'num': return self.constant(n, want)
        if n.k == 'null' and want and want[0] == 'var': return 'default', 100
        if n.k == 'null': return ('null' if want is None or w.is_reference(want) else self.constant(N('num', [], 0), want)[0]), 100
        if n.k == 'zero': return ('null' if want and w.is_reference(want) else 'default'), 100
        if n.k == 'cast' and n.c.endswith('*'): return self.convert(n.a[0], want)
        have = self.l.typ(n)
        if n.k == 'cast' and want and have and have != want and n.a[0].k == 'num': return self.convert(n.a[0], want)
        if want is None or have == want or have is None: return self.value(n)
        if n.k == 'cast' and self.l.typ(n.a[0]) == want and w.primitive(have) and w.primitive(want) and w.size(have) == w.size(want): return self.value(n.a[0])  # there and back again
        if want == ('ptr', ('prim', 1)) and w.primitive(have) in (8, 9, 10, 11, 24, 25): return '(void*)' + self.wrap(self.value(n), 90), 90
        width = w.size(have) if have[0] not in ('ptr', 'statics', 'class') else 8
        if have[0] == 'ptr' and want[0] != 'ptr': have = have[1]
        if have == want or want == OBJECT and w.is_reference(have): return self.value(n)
        inner = n.a[0] if n.k == 'typed' else n
        if inner.k in ('cell', 'load') and w.is_value(want) and want[0] == 'def':  # the struct around the field
            root, steps, _ = self.l.place(inner)
            for i in range(len(steps) - 1, -1, -1):
                if steps[i][0] != 'f' or w.size(steps[i][2] or OBJECT) != width: break
                if steps[i][2] == want: return self.print_place(root, steps[:i])
            if inner.k == 'load' and w.size(want) > inner.v[2]:  # only its beginning was mentioned
                wide = N('load', inner.a, (inner.v[0], inner.v[1], w.size(want)), inner.c)
                if self.l.typ(wide) == want: return self.place(wide)
        if inner.k == 'part' and w.is_value(want) and want[0] == 'def' and inner.v[0][0] == 'def' and inner.v[0][1] == want[1] and have[:2] != want[:2]:
            rows = w.layout(inner.v[0])
            if rows and not rows[0][0] and [a for a, _ in inner.v[1]] == [rows[0][1]]: return self.convert(inner.a[0], want)  # only the beginning of a whole struct was mentioned
        if w.is_reference(have) and w.is_reference(want):
            if w.derives(have, want): return self.value(n)
            if not w.possible(have, want) and self.names.type(want) not in map(self.names.type, (*w.ancestry(have), *w.interfaces(have))): self.never.append((have, want))
            text = self.wrap(self.value(n), 90)
            if w.derives(want, have) or self.interface(have) or self.interface(want): return '(%s)%s' % (self.names.type(want), text), 90
            return '(%s)(object)%s' % (self.names.type(want), text), 90
        a, b = w.primitive(have), w.primitive(want)
        if a and b:
            if b == 2:
                if a == 2: return self.value(n)
                return '%s != 0' % self.wrap(self.value(n), 61), 60
            if a == 2:
                if b in (8, 10, 12, 13) and not w.is_enum(want): return '%s ? 1 : 0' % self.wrap(self.value(n), 31), 30
                if b in (9, 11) or w.is_enum(want): return '%s ? %s : %s' % (self.wrap(self.value(n), 31), *(self.wrap(self.constant(N('num', [], x), want), 31) + ('u' if b in (9, 11) and not w.is_enum(want) else '') for x in (1, 0))), 30
                return '(%s)(%s ? 1 : 0)' % (self.names.type(want), self.wrap(self.value(n), 31)), 90
            text = self.value(n)
            if (a in (12, 13)) != (b in (12, 13)):  # C moved the bits, it did not convert the number
                if w.size(have) != w.size(want): raise Failure('bits of another size')
                f = {(12, 4): 'SingleToInt32Bits', (13, 8): 'DoubleToInt64Bits'}.get((a, w.size(want))) or {(4, 12): 'Int32BitsToSingle', (8, 13): 'Int64BitsToDouble'}[w.size(have), b]
                inner = text[0] if a in (12, 13, 8, 10) and not w.is_enum(have) else '(%s)%s' % ('int' if w.size(have) == 4 else 'long', self.wrap(text, 90))
                text = 'System.BitConverter.%s(%s)' % (f, inner), 100
                return text if b in (12, 13, 8, 10) and not w.is_enum(want) else ('(%s)%s' % (self.names.type(want), text[0]), 90)
            if b in WIDER.get(a, ()) and not w.is_enum(have) and not w.is_enum(want): return text
            return '(%s)%s' % (self.names.type(want), self.wrap(text, 90)), 90
        if want == OBJECT: return self.value(n)
        if w.is_value(have) and w.is_value(want):  # a struct around the wanted value, or the other way round
            t, path = have, []
            while t != want:
                rows = w.layout(t)
                if not rows or w.size(rows[0][2]) != w.size(want) and w.size(rows[0][2]) < w.size(want): break
                path = path + [(t, rows[0])]
                t = rows[0][2]
            if t == want and path:
                text = self.wrap(self.value(n), 100)
                for t, r in path: text = self.read(text, t, r)
                return text, 100
            text = self.wrapped(n, have, want)
            if text: return text
        if w.is_value(want) and w.is_reference(have) and want[0] == 'def':
            text = self.wrapped(n, have, want)
            if text: return text
        if w.is_value(have) and w.is_reference(want) and have[0] == 'def' and len(w.layout(have)) == 1 and w.layout(have)[0][2] == want: return self.read(self.wrap(self.value(n), 100), have, w.layout(have)[0]), 100
        raise Failure('%s needed, not %s' % (self.names.type(want), self.names.type(have)))

    def wrapped(self, n, have, want):
        """A struct made from its only field."""
        rows, m = self.w.layout(want), self.w.m
        if len(rows) != 1 or (self.w.size(rows[0][2]) if self.w.is_value(rows[0][2]) else 8) != (self.w.size(have) if self.w.is_value(have) else 8): return None
        d = m.types[want[1]]
        for i in range(d.methodStart, d.methodStart + d.methodCount) if d.methodCount else ():
            if m.string(m.methods[i].name) == 'op_Implicit' and i != self.l.sig.index:
                s = self.names.signature(i, want[2])
                if s.returns == want and s.params[0][0] == have: return '(%s)%s' % (self.names.type(want), self.wrap(self.value(n), 90)), 90
        return self.make(N('make', [n], want))

    def interface(self, t): return t[0] == 'def' and bool(self.w.m.types[t[1]].flags & 0x20)

    def from_bits(self, v, t):
        """A small struct given as one number."""
        w = self.w
        rows = w.layout(t) if w.is_value(t) and t[0] == 'def' else []
        if not rows or w.size(t) > 8: raise Failure('number as ' + self.names.type(t))
        v, parts = int(v) & (1 << 8 * w.size(t)) - 1, []
        for off, _, ft, *_ in rows:
            x = v >> 8 * off & (1 << 8 * w.size(ft)) - 1
            k = w.primitive(ft)
            if k in (12, 13): x = struct.unpack('<f' if k == 12 else '<d', x.to_bytes(w.size(ft), 'little'))[0]
            parts.append(N('num', [], x, self.w.native.ctype(ft).lstrip('=')))
        return self.make(N('make', parts, t))

    def constant(self, n, want):
        v, w = n.v, self.w
        if want == ('ptr', ('prim', 1)): return ('(void*)%d' % v, 90) if v else ('null', 100)
        if want and want[0] == 'ptr': want = want[1]
        k = w.primitive(want) if want else None
        if isinstance(v, float) and v == 0 and math.copysign(1, v) > 0 and k not in (12, 13) and want: v = 0  # no bit is set, whatever the type
        if isinstance(v, float) and k not in (12, 13) and want: raise Failure('fraction where %s is needed' % self.names.type(want))
        if want is None: 
            if n.c == 'bool': return 'true' if v else 'false', 100
            if isinstance(v, float): return self.real(v, True), 100
            return str(int(v)), 100 if v >= 0 else 90
        if w.is_reference(want):
            if v: raise Failure('number as an object')
            return 'null', 100
        if k is None:
            if v: return self.from_bits(v, want)
            return 'default', 100
        if k == 2: return ('true' if v else 'false'), 100
        if k in (12, 13):
            if not isinstance(v, float): v = struct.unpack('<f' if k == 12 else '<d', struct.pack('<I' if k == 12 else '<Q', int(v) & (0xFFFFFFFF if k == 12 else 0xFFFFFFFFFFFFFFFF)))[0] if n.c != 'real' else float(v)
            return self.real(v, k == 12), 100 if v >= 0 else 90
        bits = 8 * w.size(want)
        v = int(v) & ((1 << bits) - 1)
        if k in (4, 6, 8, 10, 24) and v >> bits - 1: v -= 1 << bits
        if w.is_enum(want):
            text = self.outline.enum_text(want[1], v)
            return text, 90 if text.startswith('(') else 45 if '|' in text else 100
        if k == 3: return "'%s'" % (CHAR.get(chr(v)) or (chr(v) if 32 <= v < 127 else '\\u%04X' % v)), 100
        if k in (24, 25) and not STRIPPED: return ('System.%s.Zero' % ('IntPtr' if k == 24 else 'UIntPtr'), 100) if not v else ('(System.%s)(%d)' % ('IntPtr' if k == 24 else 'UIntPtr', v), 90)
        return str(v) + {10: 'L' if abs(v) > 0x7FFFFFFF else '', 11: 'UL' if v > 0x7FFFFFFF else '', 9: 'u' if v > 0x7FFFFFFF else ''}.get(k, ''), 100 if v >= 0 else 90

    def real(self, v, single):
        unit = 'f' if single else 'd'
        if math.isnan(v): return '(0%s / 0%s)' % (unit, unit)
        if math.isinf(v): return '(%s1%s / 0%s)' % ('-' if v < 0 else '', unit, unit)
        return (short_float(v) if single else repr(v)) + unit

    def value(self, n):
        k = n.k
        if k in ('cell', 'load', 'statics'): return self.place(n)
        if k == 'typed': return self.convert(n.a[0], n.v)
        if k in ('num', 'null', 'zero'): return self.convert(n, None)
        if k == 'text': return quote(n.v), 100
        if k == 'caught':
            if not self.catching: raise Failure('exception used outside its catch block')
            return self.catching[-1], 100
        if k == 'part': return self.wrap(self.give(n.a[0], n.v[0], 100) if False else self.convert(n.a[0], n.v[0]), 100) + ''.join('.' + self.member(b or n.v[0], a) for a, b in n.v[1]), 100
        if k == 'call': return self.call(n)
        if k == 'new0': return 'new %s()' % self.names.type(n.v), 100
        if k == 'bare': return '(%s)System.Runtime.Serialization.FormatterServices.GetUninitializedObject(typeof(%s))' % (self.names.type(n.v), self.names.type(n.v)), 90
        if k == 'new':
            t, sig = n.v
            if self.w.is_delegate(t): return self.delegate(t, n.a)
            if sig: self.met(sig.index, t)
            return 'new %s(%s)' % (self.names.type(t), ', '.join(self.arguments(sig, n.a)) if sig else ''), 100
        if k == 'make': return self.make(n)
        if k == 'vec':
            op, t, how = n.v
            if how == 'v': return '-' + self.give(n.a[0], t, 91), 90
            a, b = (self.give(x, t if h == 'v' else FLOAT, LEVEL[op] + i) for i, (x, h) in enumerate(zip(n.a, how)))
            return '%s %s %s' % (a, op, b), LEVEL[op]
        if k == 'newarr':
            e, tail = n.v[1], ''
            if len(n.a) > 1: return 'new %s[] { %s }' % (self.names.type(e), ', '.join(self.give(x, e) for x in n.a[1:])), 100
            while e[0] == 'array': e, tail = e[1], tail + '[]'
            return 'new %s[%s]%s' % (self.names.type(e), self.give(n.a[0], INT), tail), 100
        if k == 'box':
            t = n.v or self.l.typ(n.a[0])
            return '(object)' + self.give(n.a[0], t, 90), 90
        if k == 'as': return '%s as %s' % (self.wrap(self.value(n.a[0]), 66), self.names.type(n.v)), 65
        if k == 'is': return '%s is %s' % (self.wrap(self.value(n.a[0]), 66), self.names.type(n.v)), 65
        if k == 'event': return '%s %s= %s' % (self.wrap(self.place(n.a[0]), 100), n.v[0], self.give(n.a[1], self.l.typ(n.a[0]), 0)), 0
        if k == 'exchange': return 'System.Threading.Interlocked.CompareExchange(ref %s, %s, %s)' % (self.wrap(self.place(n.a[0]), 0), *(self.give(x, self.l.typ(n.a[0]), 0) for x in n.a[1:])), 100
        if k == 'castclass': return '(%s)%s' % (self.names.type(n.v), self.wrap(self.value(n.a[0]), 90)), 90
        if k in ('unbox', 'unboxed') and n.v: return '(%s)%s' % (self.names.type(n.v), self.wrap(self.value(n.a[0]), 90)), 90
        if k == 'math': return self.math(n)
        if k == 'cast': return self.cast(n)
        if k == 'conv': return '(%s)%s' % (self.names.type(self.l.typ(n)), self.give(n.a[0], self.w.tree(n.v), 90)), 90
        if k == 'cond':
            t = self.l.typ(n)
            return '%s ? %s : %s' % (self.give(n.a[0], BOOL, 31), self.give(n.a[1], t, 31), self.give(n.a[2], t, 30)), 30
        if k == 'un': return self.unary(n)
        if k == 'bin': return self.binary(n)
        if k == 'class': return 'typeof(%s)' % self.names.type(n.v), 100
        if k == 'typeref': return 'typeof(%s).TypeHandle' % self.names.type(n.v), 100
        if k == 'throw': return 'throw ' + self.value(n.a[0])[0], 0
        if k == 'concat': return self.concat(n)
        if k == 'sub': return self.sub(n)
        raise Failure('expression ' + k)

    def cast(self, n):
        x = n.a[0]
        if n.c.endswith('*'): return self.value(x)
        if x.k == 'num': return self.constant(x, self.w.tree(n.c)) if self.w.tree(n.c) else self.value(x)
        to, have = self.l.typ(n), self.l.typ(x)
        if have is None or to == have: return self.value(x)
        if have[0] == 'ptr': have = have[1]
        a, b = self.w.primitive(have), self.w.primitive(to)
        return self.convert(x, to)

    def concat(self, n):
        high, low = n.v
        t = self.l.typ(n)
        if n.a[0].k == 'num' and not n.a[0].v: return self.convert(n.a[1], t)
        raise Failure('joined halves')

    def sub(self, n):
        at, size = n.v
        t = self.l.typ(n.a[0])
        if at == 0 and t and self.w.primitive(t) in (12, 13): return self.convert(n.a[0], FLOAT if size == 4 else t)
        raise Failure('part of a value')

    def unary(self, n):
        x = n.a[0]
        t = self.l.typ(x)
        if n.v == '!':
            if t and self.w.is_reference(t): return self.wrap(self.value(x), 66) + ' is null', 65
            if t and self.w.primitive(t) not in (2, None): return self.wrap(self.value(x), 61) + ' == 0', 60
            return '!' + self.give(x, BOOL, 90), 90
        return n.v + self.give(x, self.l.typ(n), 91), 90

    def binary(self, n):
        a, b, op, w = n.a[0], n.a[1], n.v, self.w
        ta, tb = self.l.typ(a), self.l.typ(b)
        level = LEVEL[op]
        if op in ('&&', '||'): return '%s %s %s' % (self.give(a, BOOL, level), op, self.give(b, BOOL, level + 1)), level
        blank = lambda x: x.k == 'null' or x.k == 'num' and not x.v
        for x, y, sign in ((a, b, op), (b, a, {'<': '>', '>': '<', '<=': '>=', '>=': '<='}.get(op, op))):  # tests of the exponent bits
            if x.k != 'cast' or x.a[0].k != 'math' or x.a[0].v != 'ABS' or y.k != 'num' or self.l.typ(x.a[0]) not in (FLOAT, DOUBLE): continue
            t, inf = self.l.typ(x.a[0]), 0x7F800000 if self.l.typ(x.a[0]) == FLOAT else 0x7FF0000000000000
            test = {('<', inf + 1): '!%s.IsNaN', ('<=', inf): '!%s.IsNaN', ('>', inf): '%s.IsNaN', ('>=', inf + 1): '%s.IsNaN', ('<', inf): '%s.IsFinite', ('==', inf): '%s.IsInfinity', ('!=', inf): '!%s.IsInfinity'}.get((sign, y.v))
            if test: return (test + '(%s)') % (self.names.type(t), self.give(x.a[0].a[0], t)), 90
        if op in ('==', '!='):
            for p, q, t in ((a, b, ta), (b, a, tb)):
                if blank(q) and t and t[0] == 'ptr' and bare(p).k in ('load', 'cell') and self.buffer(self.l.place(bare(p))[1]):
                    root, steps, _ = self.l.place(bare(p))
                    return '%s%s.IsCreated' % ('!' if op == '==' else '', self.print_place(root, steps[:-1])[0]), 90 if op == '==' else 100
                if blank(q) and t and (w.is_reference(t) or t[0] == 'ptr'): return '%s is %snull' % (self.wrap(self.value(p), 66), '' if op == '==' else 'not '), 65
            for p, q, t in ((a, b, ta), (b, a, tb)):
                if t == BOOL and q.k == 'num':
                    if bool(q.v) == (op == '=='): return self.convert(p, BOOL)
                    return self.value(negate(self.l, p)) if p.k in ('bin', 'un') else ('!' + self.give(p, BOOL, 90), 90)
            for p, q in ((a, b), (b, a)):
                if bare(q).k == 'class' and bare(p).k == 'load' and bare(p).v == (0, (), 8):
                    return '%s.GetType() %s typeof(%s)' % (self.wrap(self.value(bare(p).a[0]), 100), op, self.names.type(bare(q).v)), 60
            if ta and tb and w.is_reference(ta) and w.is_reference(tb): return '(object)%s %s (object)%s' % (self.wrap(self.value(a), 90), op, self.wrap(self.value(b), 90)), level
        if op in LEVEL and level in (60, 65) or op in '&|^' and BOOL in (ta, tb):
            if BOOL in (ta, tb): t = BOOL
            elif level == 65 and (w.is_enum(ta) or w.is_enum(tb)) and self.l.unsigned(n): t = self.common(n, ta, tb)
            elif ta and w.is_enum(ta) and (tb == ta or b.k == 'num'): t = ta
            elif tb and w.is_enum(tb) and a.k == 'num': t = tb
            else:
                t = self.common(n, ta, tb)
            if t is None and level in (60, 65) and ta == tb and ta and w.is_value(ta) and ta[0] == 'def' and len(w.layout(ta)) == 1 and w.primitive(w.layout(ta)[0][2]):  # structs of one number
                sides = [self.read(self.wrap(self.value(x), 100), ta, w.layout(ta)[0]) for x in (a, b)]
                return '%s %s %s' % (sides[0], op, sides[1]), level
            if t is None: raise Failure('comparison of unknown types')
            if t == BOOL and op == '^' and b.k == 'num': return self.value(negate(self.l, a)) if b.v else self.value(a)
            if op == '&' and t == BOOL and ta != tb and None not in (ta, tb) and a.k != 'num' and b.k != 'num':  # one bit of a number
                bit = lambda x, tx, l: self.give(x, BOOL, l) if tx == BOOL else '(%s & 1) != 0' % self.wrap(self.value(x), 55)
                return '%s & %s' % (bit(a, ta, level), bit(b, tb, level + 1)), level
            return '%s %s %s' % (self.give(a, t, level), op, self.give(b, t, level + 1)), level
        t = self.l.typ(n)
        if t is None: raise Failure('arithmetic on unknown types')
        if t[0] == 'ptr' or w.is_reference(t): raise Failure('pointer arithmetic')
        if t in (FLOAT, DOUBLE) and op in '&|^' and b.k == 'num':  # the sign bit
            sign = 1 << (31 if t == FLOAT else 63)
            v, f = int(b.v) & (2 * sign - 1), 'UnityEngine.Mathf' if t == FLOAT else 'System.Math'
            if op == '^' and v == sign: return '-' + self.give(a, t, 91), 90
            if op == '&' and v == sign - 1: return '%s.Abs(%s)' % (f, self.give(a, t)), 100
            if op == '|' and v == sign: return '-%s.Abs(%s)' % (f, self.give(a, t)), 90
            raise Failure('bits of a fraction')
        if op in ('<<', '>>'): return '%s %s %s' % (self.give(a, t, level), op, self.give(b, INT, level + 1)), level
        return '%s %s %s' % (self.give(a, t, level), op, self.give(b, t, level + 1)), level

    def common(self, n, a, b):
        if n.a[1].k == 'num' and not isinstance(n.a[1].v, float) and a or b is None: r = a
        elif n.a[0].k == 'num' and b or a is None: r = b
        else: r = None
        if r is None:
            if DOUBLE in (a, b): return DOUBLE
            if FLOAT in (a, b): return FLOAT
            a, b = self.l.promoted(a), self.l.promoted(b)
            if a is None or b is None: return a or b
            r = a if self.w.size(a) >= self.w.size(b) else b
        if n.v in ('<', '>', '<=', '>=') and self.w.primitive(r) not in (12, 13, 3) and (not self.w.is_enum(r) or self.l.unsigned(n)):
            r = self.l.promoted(r)
            wide = self.w.size(r) == 8
            r = (('prim', 11) if wide else UINT) if self.l.unsigned(n) else (('prim', 10) if wide else INT)
        return r

    def math(self, n):
        name, args = n.v, n.a
        t = self.l.typ(n)
        single = t != DOUBLE
        if name == 'RoundToInt': return 'UnityEngine.Mathf.RoundToInt(%s)' % self.give(args[0], FLOAT), 100
        if name.startswith(('Math_', 'MathF_', 'Mathf_')):
            f = name.split('_', 1)[1]
            return 'System.Math.%s(%s)' % (f, ', '.join(self.give(x, DOUBLE) for x in args)), 100
        if name in ('fmodf', 'fmod'): return '%s %% %s' % (self.give(args[0], t, 80), self.give(args[1], t, 81)), 80
        if name in MATHF: return 'UnityEngine.Mathf.%s(%s)' % (MATHF[name], ', '.join(self.give(x, FLOAT) for x in args)), 100
        if name in MATH: return 'System.Math.%s(%s)' % (MATH[name], ', '.join(self.give(x, DOUBLE) for x in args)), 100
        f = {'ABS': 'Abs', 'SQRT': 'Sqrt', 'FLOOR': 'Floor', 'CEIL': 'Ceil' if single else 'Ceiling', 'ROUND': 'Round'}.get(name)
        if name == 'NAN': return '%s.IsNaN(%s)' % (self.names.type(self.l.typ(args[0]) or FLOAT), self.value(args[0])[0]), 100
        if f: return '%s.%s(%s)' % ('UnityEngine.Mathf' if single else 'System.Math', f, self.give(args[0], t)), 100
        raise Failure('math ' + name)

    def angles(self, sig, args):
        """Quaternion.Euler(x, y, z) and q.eulerAngles, whose code compilers copy into the caller."""
        m, d = self.w.m, self.w.m.types[sig.owner[1]]
        if self.w.p.full_name(sig.owner[1]) != 'UnityEngine.Quaternion': return None
        there = {(m.string(m.methods[i].name), m.methods[i].paramCount) for i in range(d.methodStart, d.methodStart + d.methodCount)}
        x, name = strip_numbers(args[0]), self.names.type(sig.owner)
        if sig.name == 'Internal_MakePositive':
            y = times(x, 57.29578)
            y = y and strip_numbers(y)
            while y is not None and y.k == 'load' and y.v[0] == 0 and not y.v[1]: y = strip_numbers(y.a[0])
            if y is None or y.k != 'call' or ('get_eulerAngles', 0) not in there: return None
            inner, given = self.l.target(y)
            return self.give(given[0], sig.owner, 100) + '.eulerAngles' if inner.name == 'Internal_ToEulerRad' else None
        y = times(x, 0.017453292) if x.k == 'vec' else None
        if y is not None and strip_numbers(y).k == 'make' and len(strip_numbers(y).a) == 3 and ('Euler', 3) in there: return '%s.Euler(%s)' % (name, ', '.join(self.give(z, FLOAT) for z in strip_numbers(y).a))
        if y is not None and ('Euler', 1) in there: return '%s.Euler(%s)' % (name, self.give(y, sig.params[0][0]))
        rows = [degrees(y) for y in x.a] if x.k == 'make' else [None]
        if any(y is None for y in rows) or ('Euler', 3) not in there: return None
        return '%s.Euler(%s)' % (name, ', '.join(self.give(y, FLOAT) for y in rows))

    def make(self, n):
        t, m = n.v, self.w.m
        rows = self.w.layout(t)
        if len(rows) == 1 and self.l.typ(bare(n.a[0])) == t: return self.value(bare(n.a[0]))
        d = m.types[t[1]]
        for i in range(d.methodStart, d.methodStart + d.methodCount) if d.methodCount else ():
            if m.string(m.methods[i].name) != '.ctor' or m.methods[i].paramCount != len(rows) or i == self.l.sig.index: continue
            s = self.names.signature(i, t[2])
            if all(p[0] == r[2] and p[2].lower() == r[1].lower().replace('m_', '') for p, r in zip(s.params, rows)):
                return 'new %s(%s)' % (self.names.type(t), ', '.join(self.give(x, r[2]) for x, r in zip(n.a, rows))), 100
        text, late = [], []
        for x, r in zip(n.a, rows):
            if self.hidden(t, r[1], True): late.append((r, x))
            else: text.append('%s = %s' % (self.member(t, r[1], True), self.give(x, r[2])))
        text = 'new %s { %s }' % (self.names.type(t), ', '.join(text)) if text or not late else 'default(%s)' % self.names.type(t)
        for r, x in late: text = 'Il2cs.Private.With<%s, %s>(%s, "%s", %s)' % (self.names.type(t), self.names.type(r[2]), text, r[1], self.give(x, r[2]))
        return text, 100

    def delegate(self, t, args):
        x, f = bare(args[0]), bare(args[1])
        if f.k != 'method': raise Failure('delegate to an unknown method')
        index, cls, own = f.v
        s = self.names.signature(index, cls, own)
        self.met(index, s.owner, x.k == 'cell' and x.v.var.param is not None and x.v.var.param == next(iter(self.l.param), None))
        name = legal(s.name) + ('<%s>' % ', '.join(map(self.names.type, own)) if own else '')
        if s.static: text = '%s.%s' % (self.names.type(s.owner), name)
        elif x.k in ('null', 'num'): raise Failure('delegate without an object')
        else:
            have = self.l.typ(x)
            text = '%s.%s' % (self.wrap(self.convert(x, s.owner if have and self.w.is_reference(have) else have), 100), name)
        return 'new %s(%s)' % (self.names.type(t), text), 100

    # ---- places ---------------------------------------------------------------------------------
    def member(self, owner, name, writing=False):
        m = re.fullmatch(r'<(.+)>k__BackingField', name)
        if m: return legal(m[1].rsplit('.', 1)[-1])
        if owner[0] == 'def':
            full = self.w.p.full_name(owner[1]).split('<')[0]
            if full == 'System.Collections.Generic.List' and name == '_size': return 'Count'
            if full.startswith('Unity') and self.names.constant(owner[1], name): return self.names.constant(owner[1], name)
            if full == 'System.Nullable': return {'hasValue': 'HasValue', 'value': 'Value'}[name]
            if self.w.foreign(owner[1]) or self.w.is_reference(owner) and self.w.foreign(self.names.home(owner, name)[1]):
                known = self.names.property(owner, name, writing)
                if known: return legal(known.rsplit('.', 1)[-1])
                if self.hidden(owner, name, writing) and not OPEN: raise Failure('private field %s of a library' % name, self.names.type(owner))
        return legal(name)

    def read(self, text, owner, row):
        """Text of a field of a value."""
        if not self.hidden(owner, row[1]) or OPEN: return text + '.' + self.member(owner, row[1])
        name = self.names.method(owner, row[1])
        return '%s.%s()' % (text, name) if name else 'Il2cs.Private.Get<%s>(%s, "%s")' % (self.names.type(row[2]), text, row[1])

    def closed(self, owner, name):
        """Is this a field of a library that is not public?"""
        if owner[0] != 'def' or not self.w.foreign(owner[1]): return False
        d = self.w.m.types[owner[1]]
        return any(self.w.m.string(f.name) == name and self.w.p.type(f.type).attrs & 7 != 6 for f in self.w.m.fields[d.fieldStart:d.fieldStart + d.fieldCount])

    def hidden(self, owner, name, writing=False):
        """Is this a field of a library that other code cannot name, not even through a property?"""
        if owner[0] != 'def': return False
        if self.w.foreign(owner[1]) or self.w.is_reference(owner): owner = self.names.home(owner, name)
        if not self.w.foreign(owner[1]) or name[0] == '<' and not writing: return False
        key = owner, name, writing
        if key not in self.secret:
            m, d, full = self.w.m, self.w.m.types[owner[1]], self.w.p.full_name(owner[1]).split('<')[0]
            f = next((f for f in range(d.fieldStart, d.fieldStart + d.fieldCount) if m.string(m.fields[f].name) == name), None)
            hide = f is not None and self.w.p.type(m.fields[f].type).attrs & 7 != 6
            if hide and (full == 'System.Collections.Generic.List' and name == '_size' or full == 'System.Nullable'): hide = writing
            elif hide and name[0] == '<':
                prop = re.fullmatch(r'<(.+)>k__BackingField', name)
                x = next((x for x in m.properties[d.propertyStart:d.propertyStart + d.propertyCount] if prop and m.string(x.name) == prop[1]), None) if d.propertyCount else None
                hide = x is None or x.setter < 0 or m.methods[d.methodStart + x.setter].flags & 7 != 6
            elif hide: hide = not (full.startswith('Unity') and self.names.constant(owner[1], name)) and not self.names.property(owner, name, writing)
            self.secret[key] = hide
        return self.secret[key]

    def kind(self, owner, name):
        """(type of a field, is it static)"""
        for r in self.w.layout(owner):
            if r[1] == name: return r[2], False
        return next(r[2] for r in self.w.statics(owner) if r[1] == name), True

    def place(self, n, writing=False):
        root, steps, t = self.l.place(n)
        if t is None: raise Failure('several fields at once')
        return self.print_place(root, steps, writing)

    def print_place(self, root, steps, writing=False):
        level, narrow = 100, False
        if isinstance(root, tuple): text = self.names.type(root[1])
        elif isinstance(root, N):
            r = bare(root)
            text = None
            if r.k in ('load', 'cell') and (self.l.typ(r) or OBJECT)[0] == 'ptr' or r.k == 'load' and steps and steps[0][0] == 'i':
                _, inner, _ = self.l.place(r)
                if steps and steps[0][0] == 'i' and inner and inner[-1][0] == 'f' and inner[-1][1] == '_items' and self.w.p.full_name(inner[-1][2][1]).startswith('System.Collections.Generic.List<'):
                    text = self.place(r)[0]
                    text = text[:-len('._items')] if text.endswith('._items') else None
                elif self.buffer(inner):
                    text, narrow = self.print_place(self.l.place(r)[0], inner[:-1])[0], True
                    if not steps or steps[0][0] != 'i': text += '[0]'
            if text is None:
                if steps and steps[0] == ('at',) and r.k in ('addr', 'ref'): text = self.wrap(self.place(r.a[0]), 100)
                elif steps: text = self.wrap(self.value(root), 100)
                else: text, level = self.value(root)
        else:
            text = root if isinstance(root, str) else self.name(root)
        for i, s in enumerate(steps):
            if s[0] == 'f' and '^' in s[1]:  # behind a field of the same name
                name, holder = s[1].split('^')
                up = next(a for a in self.w.ancestry(s[2]) if a[0] == 'def' and a[1] == int(holder))
                parent = self.w.parent(self.l.sig.owner)
                near = text == 'this' and (OPEN or not self.hidden(up, name, writing and i == len(steps) - 1)) and parent and parent[0] == 'def' and next((n for _, n, _, f in self.w.layout(parent) if f is not None and self.w.holder(parent, f) == int(holder) and n == name), None)
                text, s = 'base' if near else '((%s)%s)' % (self.names.type(up), text), ('f', name, up)
            if s[0] == 'f' and self.hidden(s[2], s[1], writing and i == len(steps) - 1) and not OPEN:
                if writing and i == len(steps) - 1: raise Failure('private field %s of a library' % s[1])
                kind, static = self.kind(s[2], s[1])
                name = None if static else self.names.method(s[2], s[1])
                if name: text = '%s.%s()' % (text, name)
                else: text = 'Il2cs.Private.Get<%s>(%s, "%s")' % (self.names.type(kind), 'typeof(%s)' % self.names.type(s[2]) if static else text, s[1])
            elif s[0] == 'f':
                name = self.member(s[2], s[1], writing and i == len(steps) - 1)
                if name == legal(s[1]) or s[1][0] == '<': self.used(s[2], s[1], text == 'this' or isinstance(root, tuple))
                text = name if text == 'this' and name not in self.taken else '%s.%s' % (text, name)
            elif s[0] == 'i': text = '%s[%s]' % (text, self.index(s[1], s[2], narrow))
            elif s[0] == 'len': text += '.Length'
            elif s[0] == 'cast': text = '((%s)%s)' % (self.names.type(s[1]), text)
        return text, level

    def buffer(self, steps):
        """Is this the memory of a NativeArray?"""
        return bool(steps and steps[-1][0] == 'f' and steps[-1][1] == 'm_Buffer' and self.w.p.full_name(steps[-1][2][1]).startswith('Unity.Collections.NativeArray<'))

    def index(self, parts, const, narrow=False):
        out = []
        for n, scale in parts:
            x = n
            while x.k == 'cast' and x.c in ('longlong', 'int', 'ulonglong', 'uint') and self.w.primitive(self.l.typ(x.a[0]) or OBJECT) in (4, 5, 6, 7, 8): x = x.a[0]
            t = self.l.typ(x)
            text = self.wrap(self.value(x) if t is None or self.w.primitive(t) in ((4, 5, 6, 7, 8) if narrow else (4, 5, 6, 7, 8, 9, 10, 11)) and not self.w.is_enum(t) else self.convert(x, INT), 80 if scale != 1 else 75)
            out.append(text + (' * %d' % scale if scale != 1 else ''))
        text = ' + '.join(out)
        if const or not out: text = (text + (' + %d' % const if const > 0 else ' - %d' % -const)) if out else str(const)
        return text

    def first_part(self, n, owner):
        have, text = self.l.place(n)[2], self.place(n)
        if have is None or have == owner or not self.w.is_value(have) or not self.w.is_value(owner): return text
        part = self.descend(self.wrap(text, 100), have, owner)
        return (part, 100) if part else text

    def receiver(self, x, owner):
        text, have = self.reference(x), x.v.var.type[1]
        return self.descend(text, have, owner) or text if have != owner and self.w.is_value(have) and self.w.is_value(owner) else text

    def descend(self, text, have, want):
        """A struct and its first field share an address: the text of the part that has the wanted type, or None."""
        while have != want:
            rows = self.w.layout(have) if self.w.is_value(have) else []
            if not rows or rows[0][0]: return None
            text, have = self.read(text, have, rows[0]), rows[0][2]
        return text

    def reference(self, n, want=None):
        """What follows 'ref' or 'out'."""
        x = bare(n)
        if x.k in ('ref', 'addr'):
            text = None
            if want and self.w.is_value(want):
                root, steps, t = self.l.place(x.a[0])
                i = len(steps)
                while t is not None and t != want and i and steps[i - 1][0] == 'f':  # the address of a struct is also the one of its first field
                    i, t = i - 1, steps[i - 1][2]
                    if not self.w.is_value(t) or not self.w.layout(t) or self.w.layout(t)[0][1] != steps[i][1]: break
                    if t == want: text = self.print_place(root, steps[:i])[0]
            if text is None: text = self.place(x.a[0])[0]
            y = bare(x.a[0])
            if y.k == 'load' and text.endswith(')') and not y.v[0] and len(y.a) == 1 and bare(y.a[0]).k == 'call' and self.l.target(bare(y.a[0]))[0].ref: return self.value(bare(y.a[0]))[0]  # the method returned a reference
            if text.endswith(')'): raise Failure('reference to a private field of a library')
            return text
        if x.k == 'cell' and x.v.var.type and x.v.var.type[0] == 'ptr': return self.name(x.v.var)
        if x.k == 'call' and self.l.target(x)[0].ref: return self.value(x)[0]
        raise Failure('reference to a value')

    # ---- calls ----------------------------------------------------------------------------------
    def arguments(self, sig, args):
        out = []
        if len(args) < len(sig.params): raise Failure('missing arguments')
        for x, (t, mode, _) in zip(args, sig.params):
            if mode: out.append('%s %s' % (mode, self.reference(x, t[1] if t[0] == 'ptr' else None)))
            else:
                if t[0] == 'ptr': raise Failure('pointer argument')
                y = bare(x)
                if y.k in ('ref', 'addr'): x = y.a[0]
                out.append(self.give(x, t))
        return out

    def call(self, n):
        sig, args = self.l.target(n)
        w, m = self.w, self.w.m
        special = sig.flags & 0x800
        owner = self.names.type(sig.owner)
        if sig.static:
            given = args
            if sig.name == 'GetTypeFromHandle':
                x = strip_numbers(args[0])
                while x.k == 'make' and len(x.a) == 1: x = strip_numbers(x.a[0])
                if x.k == 'typeref': return 'typeof(%s)' % self.names.type(x.v), 100
            if (owner, sig.name) == ('UnityEngine.UnityString', 'Format') and not STRIPPED: return 'string.Format(%s)' % ', '.join(self.arguments(sig, given)), 100
            if sig.name in ('Internal_FromEulerRad', 'Internal_MakePositive'):
                text = self.angles(sig, args)
                if text: return text, 100
            if special and sig.name.startswith('op_'):
                t = [p[0] for p in sig.params]
                if sig.name in ('op_Implicit', 'op_Explicit') and args[0].k == 'null': return '(%s)(%s)null' % (self.names.type(sig.returns), self.names.type(t[0])), 90
                if sig.name in ('op_Implicit', 'op_Explicit'): return '(%s)%s' % (self.names.type(sig.returns), self.give(args[0], t[0], 91)), 90
                op = OPERATORS.get(sig.name)
                if op and len(t) == 2 and op in LEVEL:
                    a, b = args
                    a, b = (bare(x).a[0] if bare(x).k in ('ref', 'addr') else x for x in (a, b))
                    left, right = self.give(a, t[0], LEVEL[op]), self.give(b, t[1], LEVEL[op] + 1)
                    return '%s %s %s' % (left, op, right), LEVEL[op]
                if op and len(t) == 1: return op + self.give(args[0], t[0], 91), 90
            head = owner
        else:
            r, given = args[0], args[1:]
            x = bare(r)
            if w.is_value(sig.owner):
                direct = sig.owner not in self.l.around(x) if x.k in ('ref', 'addr') else False
                if direct and sig.owner[0] == 'prim' and (self.l.typ(x.a[0]) or ('',))[0] == 'prim' and self.l.typ(x.a[0]) != sig.owner and w.size(self.l.typ(x.a[0])) == w.size(sig.owner): direct = False  # uint.ToString is another method than int.ToString
                head = self.wrap(self.first_part(x.a[0], sig.owner) if direct else self.convert(x.a[0], sig.owner), 100) if x.k in ('ref', 'addr') else self.receiver(x, sig.owner) if x.k == 'cell' and x.v.var.type and x.v.var.type[0] == 'ptr' else self.give(x, sig.owner, 100)
            else:
                have = self.l.typ(r)
                if x.k == 'null': raise Failure('call on nothing')
                head = self.give(r, sig.owner, 100) if not (have and w.is_reference(have) and w.derives(have, sig.owner)) else self.wrap(self.value(r), 100)
                if head == 'this' and sig.flags & 0x40 and n.v.name.startswith(('shared', owner)) is False: pass
                if head == 'this' and sig.flags & 0x40 and not getattr(n, 'virtual', False) and sig.owner != self.l.sig.owner and sig.owner in w.ancestry(self.l.sig.owner) and self.overridden(sig): head = 'base'
        kind = self.names.accessor(sig.index)
        if sig.owner[0] == 'def' and w.foreign(sig.owner[1]) and m.methods[sig.index].flags & 7 != 6:  # a public member of the library that the compiler copied into its caller
            word, name = PUBLIC.get((w.p.full_name(sig.owner[1]).split('<')[0], sig.name), (None, None))
            if STRIPPED and name in ('EulerRotation', 'ToAxisAngle'): word = None
            if sig.name == 'UnsafeMov' and not STRIPPED: return '(%s)%s' % (self.names.type(sig.returns), self.give(self.inner(given[0]), sig.params[0][0], 90)), 90
            if word == 'get': return '%s.%s' % (head, name), 100
            if word == 'set': return '%s.%s = %s' % (head, name, self.give(self.inner(given[0]), sig.params[0][0])), 0
            if word == 'call': return '%s.%s(%s)' % (head, name, ', '.join(self.arguments(sig, given))), 100
            if word == 'on' and args[0].k not in ('num', 'null'): return '%s.%s(%s)' % (self.give(args[0], sig.params[0][0], 100), name, ', '.join(self.arguments(sig, given)[1:])), 100
        self.met(sig.index, sig.owner, sig.static or head in ('this', 'base'))
        prefix = '' if head == 'this' and not (kind and legal(kind[1]) in self.taken or legal(sig.name) in self.taken) else head + '.'
        if kind:
            word, name = kind
            if '.' in name: prefix = '((%s)%s).' % (name.replace('+', '.').rsplit('.', 1)[0], head)  # only reachable through the interface
            name = legal(name.rsplit('.', 1)[-1])
            many = len(sig.params) - (word == 'set')
            if word in ('get', 'set') and many: text = '%s[%s]' % (head, ', '.join(self.arguments(sig, given)[:many]))
            else: text = prefix + name
            if word == 'get': return text, 100
            last = sig.params[-1][0]
            return '%s %s %s' % (text, {'set': '=', 'add': '+=', 'remove': '-='}[word], self.give(self.inner(given[len(sig.params) - 1]), last)), 0
        if dotted(sig.name):  # an interface method that is only reachable through the interface
            kind, name = sig.name.replace('+', '.').rsplit('.', 1)
            prefix = '((%s)%s).' % (kind, head)
        elif not sig.static:
            here = self.l.sig.owner if head == 'this' else w.parent(self.l.sig.owner) if head == 'base' else self.l.typ(args[0])
            if here and self.hijacked(sig, here):  # say which class is meant
                up = w.parent(here) if head == 'this' and not getattr(n, 'virtual', False) else None
                prefix = 'base.' if up and not self.hijacked(sig, up) else '((%s)%s).' % (owner, 'this' if head == 'base' else head)
        name = legal(sig.name.rsplit('.', 1)[-1]) if dotted(sig.name) else legal(sig.name)
        own = '<%s>' % ', '.join(map(self.names.type, sig.own)) if sig.own else ''
        return '%s%s%s(%s)' % (prefix, name, own, ', '.join(self.arguments(sig, given))), 100

    def hijacked(self, sig, have):
        """Would C# rather call a method of the same name that a class further down has?"""
        m, count = self.w.m, len(sig.params)
        for t in self.w.ancestry(have) if self.w.is_reference(have) and any(t[0] == 'def' and t[1] == sig.owner[1] for t in self.w.ancestry(have)) else ():
            if t[0] != 'def' or t[1] == sig.owner[1]: return False
            d = m.types[t[1]]
            for i in range(d.methodStart, d.methodStart + d.methodCount) if d.methodCount else ():
                x = m.methods[i]
                if m.string(x.name) != sig.name or x.flags & 0x40 and not x.flags & 0x100: continue
                if x.paramCount - sum(x.paramStart + k in self.w.p.param_default for k in range(x.paramCount)) <= count <= x.paramCount: return True
        return False

    def inner(self, n):
        x = bare(n)
        return x.a[0] if x.k in ('ref', 'addr') else n

    def overridden(self, sig):
        """Does the class being written replace this virtual method?"""
        slot = self.w.m.methods[sig.index].slot
        t = self.l.sig.owner
        table = self.w.native.vtable(t) if t[0] == 'def' else []
        return slot < len(table) and table[slot] != sig.index
