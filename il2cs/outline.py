"""Writes C# declarations (no bodies) for every type, with offsets and addresses as comments."""
import math
import os
import re
from .blob import EnumValue, TypeRef
from .names import SHARED, dotted, legal, orphan, parameter
from .program import CLASS, RESERVED, VALUETYPE

ACCESS = {1: 'private', 2: 'private protected', 3: 'internal', 4: 'protected', 5: 'protected internal', 6: 'public'}
NESTED = {0: 'internal', 1: 'public', 2: 'public', 3: 'private', 4: 'protected', 5: 'internal', 6: 'private protected', 7: 'protected internal'}
HIDDEN = {'System.Runtime.CompilerServices.CompilerGeneratedAttribute', 'System.Runtime.CompilerServices.NullableAttribute',
          'System.Runtime.CompilerServices.NullableContextAttribute', 'System.Runtime.CompilerServices.IsReadOnlyAttribute',
          'System.Runtime.CompilerServices.IteratorStateMachineAttribute', 'System.Runtime.CompilerServices.AsyncStateMachineAttribute',
          'System.Runtime.CompilerServices.FixedBufferAttribute', 'System.Runtime.CompilerServices.IsUnmanagedAttribute',
          'System.Runtime.CompilerServices.IsByRefLikeAttribute', 'System.Runtime.CompilerServices.TupleElementNamesAttribute',
          'System.Runtime.CompilerServices.ExtensionAttribute', 'System.ParamArrayAttribute', 'System.Reflection.DefaultMemberAttribute'}
OPERATORS = dict(op_Addition='+', op_Subtraction='-', op_Multiply='*', op_Division='/', op_Modulus='%', op_Equality='==', op_Inequality='!=',
                 op_LessThan='<', op_GreaterThan='>', op_LessThanOrEqual='<=', op_GreaterThanOrEqual='>=', op_UnaryNegation='-',
                 op_UnaryPlus='+', op_LogicalNot='!', op_OnesComplement='~', op_BitwiseAnd='&', op_BitwiseOr='|', op_ExclusiveOr='^',
                 op_LeftShift='<<', op_RightShift='>>', op_Increment='++', op_Decrement='--', op_True='true', op_False='false')


def quote(s):
    out = []
    for c in s:
        n = ord(c)
        out.append({'"': '\\"', '\\': '\\\\', '\n': '\\n', '\r': '\\r', '\t': '\\t', '\0': '\\0'}.get(c) or (c if 32 <= n < 127 or n > 160 and c.isprintable() else '\\u%04X' % (n & 0xFFFF)))
    return '"' + ''.join(out) + '"'


def ident(name):
    return '@' + name if name in RESERVED else name


def explicit(name):
    """Interface.Method, with the parts C# spells differently."""
    return name.replace('+', '.')


def split_arguments(name):
    """['int', 'List<a, b>'] of 'X<int, List<a, b>>'."""
    out, depth = [''], 0
    for c in name.partition('<')[2][:-1]:
        depth += (c in '<(') - (c in '>)')
        if c == ',' and not depth: out.append('')
        else: out[-1] += c
    return [x.strip() for x in out if x.strip()]


def generated(name):
    """Names only a compiler can produce: closures, state machines, Burst wrappers."""
    return name.startswith('<') or '$' in name


REMOVED = {  # members of interfaces that builds drop when nothing calls them; a class has to have them all the same
    'System.Collections.Generic.ISet': [('void', 'ExceptWith(System.Collections.Generic.IEnumerable<{0}> other)'), ('void', 'IntersectWith(System.Collections.Generic.IEnumerable<{0}> other)'),
        ('bool', 'IsProperSubsetOf(System.Collections.Generic.IEnumerable<{0}> other)'), ('bool', 'IsProperSupersetOf(System.Collections.Generic.IEnumerable<{0}> other)'),
        ('bool', 'IsSubsetOf(System.Collections.Generic.IEnumerable<{0}> other)'), ('bool', 'IsSupersetOf(System.Collections.Generic.IEnumerable<{0}> other)'),
        ('bool', 'Overlaps(System.Collections.Generic.IEnumerable<{0}> other)'), ('bool', 'SetEquals(System.Collections.Generic.IEnumerable<{0}> other)'),
        ('void', 'SymmetricExceptWith(System.Collections.Generic.IEnumerable<{0}> other)'), ('void', 'UnionWith(System.Collections.Generic.IEnumerable<{0}> other)')],
    'System.Collections.ICollection': [('int', 'Count'), ('bool', 'IsSynchronized'), ('object', 'SyncRoot'), ('void', 'CopyTo(System.Array array, int index)')],
    'System.Collections.IDictionary': [('bool', 'IsFixedSize'), ('bool', 'IsReadOnly'), ('System.Collections.ICollection', 'Keys'), ('System.Collections.ICollection', 'Values'), ('bool', 'Contains(object key)'),
        ('void', 'Add(object key, object value)'), ('void', 'Remove(object key)'), ('void', 'Clear()'), ('System.Collections.IDictionaryEnumerator', 'GetEnumerator()')],
    'System.Collections.IList': [('bool', 'IsFixedSize'), ('bool', 'IsReadOnly'), ('int', 'Add(object value)'), ('void', 'Clear()'), ('bool', 'Contains(object value)'), ('int', 'IndexOf(object value)'),
        ('void', 'Insert(int index, object value)'), ('void', 'Remove(object value)'), ('void', 'RemoveAt(int index)')],
    'System.Collections.Generic.IDictionary': [('System.Collections.Generic.ICollection<{0}>', 'Keys'), ('System.Collections.Generic.ICollection<{1}>', 'Values')],
    'System.Collections.Generic.IReadOnlyDictionary': [('System.Collections.Generic.IEnumerable<{0}>', 'Keys'), ('System.Collections.Generic.IEnumerable<{1}>', 'Values'), ('{1}', 'this[{0} key]')],
    'UnityEngine.InputSystem.IInputActionCollection': [('UnityEngine.InputSystem.InputBinding?', 'bindingMask'), ('UnityEngine.InputSystem.Utilities.ReadOnlyArray<UnityEngine.InputSystem.InputDevice>?', 'devices'),
        ('bool', 'Contains(UnityEngine.InputSystem.InputAction action)')]}
WRITTEN = {'bindingMask', 'devices'}  # these have a setter too


class Outline:
    def __init__(self, program, body=None, starts=None, silent=None, needed=None, chain=None):
        """body(method, indent) gives the text of a method, starts the first values of fields, silent(method) tells which constructors go without saying,
        needed has the members that code outside their class uses, chain(type) gives ': base(...)' where the base class cannot do without it."""
        self.chain = chain
        self.p, self.m, self.body = program, program.meta, body
        self.loose = set()  # classes in which nothing is 'readonly' or 'in': the code was put into other classes, which C# does not allow then
        self.imports = {}  # method: (library, entry point, convention, character set)
        self.starts, self.silent, self.needed, self._root = starts or {}, silent, needed, {}
        self.roots = {self.root(i) for i in needed if isinstance(i, int)} if needed is not None else None

    def root(self, index):
        """The first declaration of a virtual method."""
        if index not in self._root:
            x, found = self.m.methods[index], index
            t = self.m.types[x.declaring]
            while x.flags & 0x140 == 0x40 and t.parent >= 0:
                parent = self.p.type(t.parent)
                up = self.p.definition(parent)
                if up is None: break
                t = self.m.types[up]
                hit = next((i for i in range(t.methodStart, t.methodStart + t.methodCount) if self.m.methods[i].slot == x.slot and self.m.methods[i].flags & 0x40), None) if t.methodCount else None
                if hit is not None: found, x = hit, self.m.methods[hit]
            self._root[index] = found
        return self._root[index]

    def access(self, index):
        """Access of a method. Code the compiler moved between classes needs members it could not reach otherwise; 'internal' changes nothing else."""
        word = ACCESS.get(self.m.methods[index].flags & 7, '')
        top = self.root(index)
        if self.p.type_image[self.m.methods[top].declaring] != self.p.type_image[self.m.methods[index].declaring] and top != index: return word if self.needed is None else self._wider(word, top)
        if self.body and (self.needed is None or top in self.roots): word = {'private': 'internal', 'private protected': 'protected internal', 'protected': 'protected internal'}.get(word, word)
        return word

    def _wider(self, word, top):
        """An override in another assembly than the first declaration; both are ours if that one was asked for."""
        return {'private protected': 'protected internal', 'protected': 'protected internal'}.get(word, word) if self.body and top in self.roots else word

    # ---- values ---------------------------------------------------------------------------------
    def enum_text(self, index, value):
        t, name = self.m.types[index], self.p.full_name(index)
        if name in SHARED: return str(value)
        members = {}
        for f in range(t.fieldStart, t.fieldStart + t.fieldCount):
            if f in self.p.field_default:
                members.setdefault(self.p.constant(self.p.field_default[f]), self.m.string(self.m.fields[f].name))
        if value in members: return '%s.%s' % (name, ident(members[value]))
        parts, rest = [], value
        for v, n in sorted(members.items(), key=lambda x: -x[0]):
            if v > 0 and rest > 0 and rest & v == v:
                parts.append('%s.%s' % (name, ident(n))); rest &= ~v
        if value > 0 and rest == 0: return ' | '.join(parts)
        return '(%s)(%d)' % (name, value)

    def value(self, v, t=None):
        if isinstance(v, TypeRef): return 'null' if v.index < 0 else 'typeof(%s)' % self.p.name(self.p.type(v.index))
        if isinstance(v, EnumValue): return self.enum_text(self.p.type(v.type).data, v.value)
        if t is not None and t.kind == VALUETYPE and v is not None and not isinstance(v, (list, str)):
            return self.enum_text(t.data, v) if self.m.types[t.data].bits & 2 else 'default'
        if v is None: return 'null' if t is None or t.kind != VALUETYPE else 'default'
        if isinstance(v, bool): return 'true' if v else 'false'
        if isinstance(v, str): return quote(v)
        if isinstance(v, list): return 'new%s[] { %s }' % (' string' if all(isinstance(x, str) for x in v) else ' object' if not v else '', ', '.join(map(self.value, v)))
        kind = t.kind if t else 0
        if isinstance(v, float):
            unit = 'f' if kind != 13 else 'd'  # the named constants may be stripped from the game
            if math.isnan(v): return '(0%s / 0%s)' % (unit, unit)
            if math.isinf(v): return '(%s1%s / 0%s)' % ('' if v > 0 else '-', unit, unit)
            if kind == 13: return repr(v) + 'd'
            return short_float(v) + 'f'
        if kind == 3: return "'\\u%04X'" % v
        return str(v) + {10: 'L', 11: 'UL', 9: 'U'}.get(kind, '')

    def attributes(self, type_index, token, pad, target=''):
        out = []
        for ctor, args, named in self.p.attributes(self.p.type_image[type_index], token):
            name = self.p.full_name(self.m.methods[ctor].declaring)
            if name in HIDDEN or any(isinstance(a, TypeRef) and a.index >= 0 and '$' in self.p.name(self.p.type(a.index)) for a in args): continue
            params = [self.m.parameters[self.m.methods[ctor].paramStart + i] for i in range(self.m.methods[ctor].paramCount)]
            text = []
            for a, prm in zip(args, params):
                pt = self.p.type(prm.type)
                if isinstance(a, list): text.append('new %s { %s }' % (self.p.name(pt), ', '.join(self.value(x) for x in a)))
                else: text.append(self.value(a, None if isinstance(a, (EnumValue, TypeRef)) else pt))
            text += ['%s = %s' % (n, self.value(v)) for n, v in named]
            out.append('%s[%s%s%s]\n' % (pad, target, name[:-9] if name.endswith('Attribute') else name, '(%s)' % ', '.join(text) if text else ''))
        return ''.join(out)

    # ---- members --------------------------------------------------------------------------------
    def params(self, type_index, method):
        out = []
        for i in range(method.paramStart, method.paramStart + method.paramCount):
            row, t = self.m.parameters[i], self.p.type(self.m.parameters[i].type)
            attrs = [self.p.full_name(self.m.methods[c].declaring) for c, _, _ in self.p.attributes(self.p.type_image[type_index], row.token)]
            prefix = 'params ' if 'System.ParamArrayAttribute' in attrs else ''
            if t.byref: prefix = 'out ' if t.attrs & 3 == 2 else 'in ' if 'System.Runtime.CompilerServices.IsReadOnlyAttribute' in attrs and not (type_index in self.loose and not self.m.string(method.name).startswith('op_')) else 'ref '
            default = ''
            if i in self.p.param_default and not t.byref:
                d = self.p.param_default[i]
                default = ' = ' + ('default' if d.data < 0 and t.kind in (VALUETYPE, 21) else self.value(self.p.constant(d), t))
            out.append('%s%s %s%s' % (prefix, self.p.name(t), parameter(self.m.string(row.name), i - method.paramStart), default))
        for i in range(len(out) - 2, -1, -1):  # generated methods may have defaults in the middle
            if ' = ' in out[i] and ' = ' not in out[i + 1] and not out[i + 1].startswith('params '): out[i] = out[i].split(' = ')[0]
        if out and 'System.Runtime.CompilerServices.ExtensionAttribute' in [
                self.p.full_name(self.m.methods[c].declaring) for c, _, _ in self.p.attributes(self.p.type_image[type_index], method.token)]:
            out[0] = 'this ' + out[0]
        return out

    def constraints(self, container, inherited=0):
        if container < 0: return ''
        c, out = self.m.genericContainers[container], []
        for i in range(c.start + inherited, c.start + c.count):
            g = self.m.genericParams[i]
            names = [self.p.name(self.p.type(self.m.genericConstraints[k])) for k in range(g.constraintStart, g.constraintStart + g.constraintCount)]
            if g.flags & 8: names = ['struct'] + [n for n in names if n != 'System.ValueType']
            elif g.flags & 4: names.insert(0, 'class')
            if g.flags & 16 and not g.flags & 8: names.append('new()')
            names = [n for n in names if n != 'object']
            if names: out.append(' where %s : %s' % (self.m.string(g.name), ', '.join(names)))
        return ''.join(out)

    def modifiers(self, index, owner):
        method = self.m.methods[index]
        f = method.flags
        if owner.flags & 0x20: return ''
        s = self.access(index) + ' '
        if f & 0x47 == 0x41 and not dotted(self.m.string(method.name)): return 'public '  # generated classes hide their interface methods
        if f & 0x10: s += 'static '
        if f & 0x40:
            if f & 0x400: s += 'abstract ' if f & 0x100 else 'abstract override '
            elif f & 0x100: s += '' if f & 0x20 else 'virtual '
            else: s += 'sealed override ' if f & 0x20 else 'override '
        if f & 0x2000 or method.iflags & 0x1000: s += 'extern '
        return s

    def body_of(self, index, pad):
        m = self.m.methods[index]
        if m.flags & 0x400 or m.flags & 0x2000 or m.iflags & 0x1000: return ';\n'
        text = self.body(index, pad) if self.body else None
        return text if text else ' { throw null; }\n'

    def imported(self, index, name):
        library, entry, convention, characters = self.imports[index]
        more = ['EntryPoint = "%s"' % entry] if entry != name else []
        if 1 < convention < 6: more.append('CallingConvention = System.Runtime.InteropServices.CallingConvention.%s' % {2: 'StdCall', 3: 'ThisCall', 4: 'FastCall'}.get(convention, 'Winapi'))
        elif convention == 1: more.append('CallingConvention = System.Runtime.InteropServices.CallingConvention.Cdecl')
        if characters in (0, 1): more.append('CharSet = System.Runtime.InteropServices.CharSet.%s' % ('Ansi', 'Unicode')[characters])
        return '[System.Runtime.InteropServices.DllImport("%s"%s)]' % (library, ''.join(', ' + x for x in more))

    def method(self, type_index, index, pad):
        owner, x = self.m.types[type_index], self.m.methods[index]
        name = self.m.string(x.name)
        address = self.p.method_address(index)
        head = '%s// %s%s\n' % (pad, '0x%X' % address if address else 'no code', ' slot %d' % x.slot if x.slot != 0xFFFF else '')
        head += self.attributes(type_index, x.token, pad)
        if index in self.imports: head += pad + self.imported(index, name) + '\n'
        params, returns, mod = ', '.join(self.params(type_index, x)), self.p.type(x.returns), self.modifiers(index, owner)
        result = ('ref ' if returns.byref else '') + self.p.name(returns)
        generics = self.p.generic_names(x.container)
        if name == '.cctor': line = 'static %s()' % ident(self.p.simple_name(type_index))
        elif name == '.ctor': line = '%s%s(%s)' % (mod, ident(self.p.simple_name(type_index)), params)
        elif name in OPERATORS: line = '%s%s operator %s(%s)' % (mod, result, OPERATORS[name], params)
        elif name in ('op_Implicit', 'op_Explicit'): line = '%s%s operator %s(%s)' % (mod, name[3:].lower(), result, params)
        elif name == 'Finalize' and x.flags & 0x40 and not x.paramCount: line = '~%s()' % self.p.simple_name(type_index)
        else:
            if dotted(name): mod = 'extern ' if 'extern' in mod else ''
            line = '%s%s %s%s(%s)' % (mod, result, explicit(name) if dotted(name) else legal(name), '<%s>' % ', '.join(generics) if generics else '', params)
            if not dotted(name) and 'override' not in mod: line += self.constraints(x.container)
        return head + pad + line + self.body_of(index, pad)

    def accessor(self, type_index, index, word, pad, widest):
        access = self.access(index)
        prefix = access + ' ' if access != widest and not self.m.types[type_index].flags & 0x20 else ''
        return '%s    %s%s%s' % (pad, prefix, word, self.body_of(index, pad + '    '))

    def member(self, type_index, name, kind, pair, pad, token):
        """Property or event built from its accessor methods."""
        order = ['private', 'private protected', 'internal', 'protected', 'protected internal', 'public']
        methods = [(w, i) for w, i in pair if i is not None]
        lead = self.m.methods[methods[0][1]]
        widest = max((self.access(i) for _, i in methods), key=order.index)
        mod = self.modifiers(methods[0][1], self.m.types[type_index])
        if mod and '.' not in name: mod = widest + mod[len(self.access(methods[0][1])):]
        elif '.' in name: mod = ''
        params = self.params(type_index, lead)
        if methods[0][0] == 'get':
            t = self.p.type(lead.returns); result = ('ref ' if t.byref else '') + self.p.name(t)
        else:
            result = self.p.name(self.p.type(self.m.parameters[lead.paramStart + lead.paramCount - 1].type)); params = params[:-1]
        title = ident(name)
        if params: title = (name.rsplit('.', 1)[0] + '.' if '.' in name else '') + 'this[%s]' % ', '.join(params)
        text = self.attributes(type_index, token, pad)
        owner = self.m.types[type_index]
        fields = {self.m.string(f.name): k for k, f in enumerate(self.m.fields[owner.fieldStart:owner.fieldStart + owner.fieldCount])} if owner.fieldCount else {}
        backing = name if kind == 'event' else '<%s>k__BackingField' % name
        if backing in fields:
            text += ''.join(self.attributes(type_index, self.m.fields[owner.fieldStart + fields[backing]].token, pad, 'field: ').splitlines(True))
            at = ' // 0x%X\n' % (self.p.field_offset(type_index, fields[backing]) & 0xFFFFFFFF)
            if kind == 'event':  # other classes may only add to an event, but the compiler has put such code there
                free = self.body and (type_index, backing) in (self.needed or ()) and not lead.flags & 0x40
                return '%s%s%s%s%s %s;%s' % (text, pad, mod, '' if free else 'event ', result, title, at)
            words = []
            for w, i in methods:
                access = self.access(i)
                if w == 'set' and len(methods) == 1: words.append('get;')  # the unused getter was stripped
                words.append((access + ' ' if access != widest else '') + w + ';')
            start = self.starts.get(type_index, {}).get(backing)
            return '%s%s%s%s %s { %s }%s%s' % (text, pad, mod, result, title, ' '.join(words), ' = %s;' % start if start else '', at)
        return '%s%s%s%s%s %s\n%s{\n%s%s}\n' % (text, pad, mod, 'event ' if kind == 'event' else '', result, title, pad,
                                                  ''.join(self.accessor(type_index, i, w, pad, widest) for w, i in methods), pad)

    # ---- types ----------------------------------------------------------------------------------
    def type(self, index, pad=''):
        t, m, p = self.m.types[index], self.m, self.p
        names = p.generic_names(t.container)
        outer = p.outer(index)
        above = len(p.generic_names(m.types[outer].container)) if outer is not None else 0
        names = names[above:]
        name = ident(p.simple_name(index)) + ('<%s>' % ', '.join(names) if names else '')
        text = '%s// type %d\n%s' % (pad, index, self.attributes(index, t.token, pad))
        if t.flags & 0x2000: text += pad + '[System.Serializable]\n'
        access = NESTED[t.flags & 7]
        if self.body: access = {'private': 'internal', 'private protected': 'internal', 'protected': 'protected internal'}.get(access, access)
        parent = p.name(p.type(t.parent)) if t.parent >= 0 else ''
        bases = [p.name(p.type(i)) for i in m.interfaces[t.interfaceStart:t.interfaceStart + t.interfaceCount]] if t.interfaceCount else []
        fields = range(t.fieldStart, t.fieldStart + t.fieldCount)
        if t.bits & 2:
            base = p.name(p.type(t.element))
            text += '%s%s enum %s%s\n%s{\n' % (pad, access, name, ' : ' + base if base != 'int' else '', pad)
            for f in fields:
                if f in p.field_default:
                    text += self.attributes(index, m.fields[f].token, pad + '    ')
                    text += '%s    %s = %s,\n' % (pad, ident(m.string(m.fields[f].name)), p.constant(p.field_default[f]))
            return text + pad + '}\n'
        methods = range(t.methodStart, t.methodStart + t.methodCount) if t.methodCount else ()
        if parent == 'System.MulticastDelegate':
            invoke = next(i for i in methods if m.string(m.methods[i].name) == 'Invoke')
            return text + '%s%s delegate %s %s(%s)%s;\n' % (pad, access, p.name(p.type(m.methods[invoke].returns)), name,
                                                              ', '.join(self.params(index, m.methods[invoke])), self.constraints(t.container, above))
        if t.flags & 0x20: kind = 'interface'
        elif t.bits & 1: kind = 'struct'
        else: kind = ('static ' if t.flags & 0x180 == 0x180 else 'abstract ' if t.flags & 0x80 else 'sealed ' if t.flags & 0x100 else '') + 'class'
        if parent and parent not in ('object', 'System.ValueType'): bases.insert(0, parent)
        text += '%s%s %s %s%s%s\n%s{\n' % (pad, access, kind, name, ' : ' + ', '.join(bases) if bases else '', self.constraints(t.container, above), pad)
        inner = pad + '    '
        events = {m.string(e.name) for e in m.events[t.eventStart:t.eventStart + t.eventCount]} if t.eventCount else set()
        for k, f in enumerate(fields):
            row, ft = m.fields[f], p.type(m.fields[f].type)
            field = m.string(row.name)
            if field in events or '$' in p.name(ft) + field and not self.body: continue
            if field.startswith('<') and (field.endswith('k__BackingField') or not self.body): continue
            text += self.attributes(index, row.token, inner)
            if ft.attrs & 0x80: text += inner + '[System.NonSerialized]\n'
            mod = {1: 'private ', 2: 'private protected ', 3: 'internal ', 4: 'protected ', 5: 'protected internal ', 6: 'public '}.get(ft.attrs & 7, '')
            literal = ft.attrs & 0x40
            mod += 'const ' if literal else ('static ' if ft.attrs & 0x10 else '') + ('readonly ' if ft.attrs & 0x20 and index not in self.loose else '')
            value = ' = ' + self.value(p.constant(p.field_default[f]), ft) if literal and f in p.field_default else ''
            if ft.kind == VALUETYPE and m.string(m.types[ft.data].name).endswith('e__FixedBuffer'):
                item = p.type(m.fields[m.types[ft.data].fieldStart].type)
                size = next((a[1] for c, a, _ in p.attributes(p.type_image[index], row.token)
                             if p.full_name(m.methods[c].declaring).endswith('FixedBufferAttribute')), 1)
                text += '%s%sunsafe fixed %s %s[%d]; // 0x%X\n' % (inner, mod, p.name(item), ident(field), size, p.field_offset(index, k) & 0xFFFFFFFF)
                continue
            if field in self.starts.get(index, ()): value = ' = ' + self.starts[index][field]
            text += '%s%s%s %s%s; // 0x%X\n' % (inner, self.opened(mod, (index, field)), p.name(ft), legal(field), value, p.field_offset(index, k) & 0xFFFFFFFF)
        used = set()
        if t.propertyCount:
            for row in m.properties[t.propertyStart:t.propertyStart + t.propertyCount]:
                pair = [('get', t.methodStart + row.getter if row.getter >= 0 else None), ('set', t.methodStart + row.setter if row.setter >= 0 else None)]
                used.update(i for _, i in pair if i is not None)
                text += '\n' + self.member(index, m.string(row.name), 'property', pair, inner, row.token)
        lost = {}
        for i in methods:
            a = orphan(m, i) if i not in used else None
            if a: lost.setdefault(m.string(m.methods[i].name).rpartition('.')[0] + '.' * ('.' in m.string(m.methods[i].name)) + a[2], []).append((a[1], i))
        for name in [m.string(m.methods[i].name) for i in methods]:  # C# wants both operators of a pair; builds drop the one that is not used
            other = {'op_Equality': 'op_Inequality', 'op_Inequality': 'op_Equality'}.get(name)
            if other and self.body and not any(m.string(m.methods[i].name) == other for i in methods):
                me = p.name(p.type(t.byval)) if not names else p.full_name(index)
                text += '\n%s// not in the game\n%spublic static bool operator %s(%s a, %s b) { return !(a %s b); }\n' % (inner, inner, OPERATORS[other], me, me, OPERATORS[name])
        for name, pair in lost.items():
            used.update(i for _, i in pair)
            text += '\n' + self.member(index, name, 'property', sorted(pair), inner, 0)
        if t.eventCount:
            for row in m.events[t.eventStart:t.eventStart + t.eventCount]:
                pair = [('add', t.methodStart + row.add if row.add >= 0 else None), ('remove', t.methodStart + row.remove if row.remove >= 0 else None)]
                used.update(i for _, i in pair if i is not None)
                text += '\n' + self.member(index, m.string(row.name), 'event', pair, inner, row.token)
        for i in methods:
            if self.silent and m.string(m.methods[i].name) in ('.ctor', '.cctor') and self.silent(i) and self.implied(t, i): continue
            if i not in used and (self.body or not generated(m.string(m.methods[i].name))): text += '\n' + self.method(index, i, inner)
        if self.body and not os.environ.get('IL2CS_STRIPPED') and kind != 'interface': text += self.removed(t, methods, inner)
        if self.chain and not any(m.string(m.methods[i].name) == '.ctor' for i in methods) and self.chain(index):  # it was removed, because nothing in the game used it
            text += '\n%s// not in the game\n%sprotected %s()%s { throw null; }\n' % (inner, inner, ident(p.simple_name(index)), self.chain(index))
        if t.nestedCount:
            for n in m.nestedTypes[t.nestedStart:t.nestedStart + t.nestedCount]:
                if self.body or not generated(m.string(m.types[n].name)): text += '\n' + self.type(n, inner)
        head, brace, rest = text.partition('\n%s{\n' % pad)
        if '*' in re.sub(r'//.*', '', rest): text = head.replace(access + ' ', access + ' unsafe ', 1) + brace + rest
        return text + pad + '}\n'

    def removed(self, t, methods, pad):
        """Members of interfaces that were dropped from the game, because nothing in it calls them."""
        text, have = '', {self.m.string(self.m.methods[i].name).rpartition('.')[2] for i in methods}
        for i in self.m.interfaces[t.interfaceStart:t.interfaceStart + t.interfaceCount] if t.interfaceCount else ():
            face = self.p.name(self.p.type(i))
            for returns, member in REMOVED.get(face.split('<')[0], ()):
                word = re.match(r'\w+', member)[0]
                getter = 'get_' + ('Item' if word == 'this' else word)
                if '(' in member and word in have or '(' not in member and getter in have and (word not in WRITTEN or 'set_' + word in have): continue
                args = split_arguments(face)
                line = '%s %s.%s' % (returns, face, member)
                for k, a in enumerate(args): line = line.replace('{%d}' % k, a)
                both = '' if word not in WRITTEN else ' set { %s = value; }' % word if 'set_' + word in have else ' set { throw new System.NotSupportedException(); }'
                text += '\n%s// not in the game\n%s%s\n' % (pad, pad, line + (' { throw new System.NotSupportedException(); }' if '(' in member else ' { get { throw new System.NotSupportedException(); }%s }' % both))
        return text

    def opened(self, mod, field):
        if not self.body or self.needed is not None and field not in self.needed: return mod
        return re.sub(r'^(private protected|protected) ', 'protected internal ', mod).replace('private ', 'internal ')

    def implied(self, t, index):
        """Does C# write this empty constructor itself?"""
        x, m = self.m.methods[index], self.m
        if m.string(x.name) == '.cctor': return bool(t.flags & 0x100000)
        alone = sum(m.string(m.methods[i].name) == '.ctor' for i in range(t.methodStart, t.methodStart + t.methodCount)) == 1
        return alone and not x.paramCount and not t.bits & 1 and x.flags & 7 == (4 if t.flags & 0x80 else 6) and not self.p.attributes(self.p.type_image[x.declaring], x.token)

    def file(self, index):
        ns = self.m.string(self.m.types[index].ns)
        return 'namespace %s\n{\n%s}\n' % (ns, self.type(index, '    ')) if ns else self.type(index)


def short_float(v):
    import struct
    for digits in range(1, 10):
        s = '%.*g' % (digits, v)
        if abs(float(s)) <= 3.4028234663852886e38 and struct.pack('<f', float(s)) == struct.pack('<f', v): return spelled(s)
    return spelled(repr(v))


def spelled(s):
    """5000 instead of 5e+03"""
    from decimal import Decimal
    if 'e' not in s: return s
    base, power = s.split('e')
    return format(Decimal(s), 'f') if -7 < int(power) < 9 else '%se%d' % (base, int(power))
