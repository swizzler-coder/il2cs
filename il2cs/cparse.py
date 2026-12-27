"""Parser for the C that Ghidra's decompiler prints. Produces small tuple trees.

Expressions: ('id', n) ('num', text) ('str', text) ('chr', text) ('call', f, [a]) ('index', a, i) ('dot', a, name) ('arrow', a, name)
             ('cast', type, a) ('un', op, a) ('post', op, a) ('bin', op, a, b) ('assign', op, a, b) ('cond', c, a, b) ('comma', [a])
Statements:  ('expr', e) ('if', c, then, else) ('while', c, body) ('dowhile', body, c) ('for', a, c, b, body) ('switch', e, body)
             ('case', e) ('default',) ('label', n) ('goto', n) ('break',) ('continue',) ('return', e) ('block', [s])
"""
import re

TOKEN = re.compile(r'''\s+|/\*.*?\*/|//[^\n]*
    |(?P<str>[uUL]?"(?:\\.|[^"\\])*")|(?P<chr>[uUL]?'(?:\\.|[^'\\])*')
    |(?P<num>0x[0-9a-fA-F]+[uUlL]*|\d+\.\d*(?:[eE][+-]?\d+)?[fF]?|\d+(?:[eE][+-]?\d+)?[uUlLfF]*)
    |(?P<id>[A-Za-z_$][\w$]*(?:::[A-Za-z_~$][\w$]*)*)
    |(?P<op>->|<<=|>>=|\+\+|--|<<|>>|<=|>=|==|!=|&&|\|\||[-+*/%&|^]=|[-+*/%&|^~!<>=?:;,.(){}\[\]])''', re.S | re.X)
BUILTIN = set('void bool char wchar16 wchar32 sbyte byte short ushort int uint long ulong longlong ulonglong float double float10 float16 code '
              'undefined undefined1 undefined2 undefined3 undefined4 undefined5 undefined6 undefined7 undefined8 int3 uint3 int5 uint5 int6 uint6 '
              'int7 uint7 int16 uint16 unkbyte9 unkbyte10 unkuint9 unkuint10 unkint9 unkint10 size_t dword qword word uchar schar'.split())
LEVELS = [('||',), ('&&',), ('|',), ('^',), ('&',), ('==', '!='), ('<', '>', '<=', '>='), ('<<', '>>'), ('+', '-'), ('*', '/', '%')]
ASSIGN = {'=', '+=', '-=', '*=', '/=', '%=', '&=', '|=', '^=', '<<=', '>>='}


class ParseError(ValueError):
    pass


class Parser:
    def __init__(self, text, types):
        self.types, self.tokens, i = types, [], 0
        while i < len(text):
            m = TOKEN.match(text, i)
            if not m: raise ParseError('unexpected %r' % text[i:i + 20])
            if m.lastgroup: self.tokens.append((m.lastgroup, m.group()))
            i = m.end()
        self.tokens += [('end', '')] * 4
        self.i = 0

    # ---- helpers --------------------------------------------------------------------------------
    def peek(self, k=0): return self.tokens[self.i + k][1] if self.tokens[self.i + k][0] in ('op', 'id') else ''

    def take(self, text=None):
        kind, value = self.tokens[self.i]
        if text is not None and value != text:
            raise ParseError('expected %r near %s' % (text, ' '.join(t[1] for t in self.tokens[max(0, self.i - 6):self.i + 6])))
        self.i += 1
        return value

    def accept(self, text):
        if self.tokens[self.i][1] == text and self.tokens[self.i][0] in ('op', 'id'):
            self.i += 1
            return True
        return False

    def is_type(self, k=0):
        kind, value = self.tokens[self.i + k]
        return kind == 'id' and (value[value.startswith('to_') and 3:] in BUILTIN or value in self.types or value.startswith(('undefined', 'unk')))

    def type_name(self):
        base = self.take()
        stars = 0
        while self.accept('*'): stars += 1
        return base + '*' * stars

    # ---- function -------------------------------------------------------------------------------
    def function(self):
        """(name, return type, [(type, name)], [(type, name, count)], [statements])"""
        returns = self.type_name()
        while self.tokens[self.i][0] == 'id' and self.tokens[self.i + 1][0] == 'id': self.i += 1  # calling convention
        name = self.take()
        self.take('(')
        params = []
        while not self.accept(')'):
            if self.accept('...'): continue
            t = self.type_name()
            n = self.take() if self.tokens[self.i][0] == 'id' else ''
            while self.accept('['): self.take(); self.take(']'); t += '*'
            if n: params.append((t, n))
            self.accept(',')
        self.take('{')
        local = []
        while self.tokens[self.i][0] == 'id' and self.declaration_follows():
            t = self.type_name()
            if self.accept('('):  # pointer to array: type (*name) [n]
                self.take('*'); n = self.take(); self.take(')'); t += '*'
            else: n = self.take()
            count = 0
            while self.accept('['): count = max(count, 1) * int(self.take(), 0); self.take(']')
            self.take(';')
            local.append((t, n, count))
        body = []
        while not self.accept('}'): body.append(self.statement())
        return name, returns, params, local, body

    def declaration_follows(self):
        k = 1
        while self.tokens[self.i + k][1] == '*': k += 1
        if self.tokens[self.i][1] in ('if', 'while', 'for', 'switch', 'return', 'do', 'goto'): return False
        if self.tokens[self.i + k][1] == '(' and self.tokens[self.i + k + 1][1] == '*': return self.tokens[self.i + k + 3][1] == ')'
        return self.tokens[self.i + k][0] == 'id' and self.tokens[self.i + k + 1][1] in (';', '[')

    # ---- statements -----------------------------------------------------------------------------
    def block(self):
        if not self.accept('{'): return [self.statement()]
        out = []
        while not self.accept('}'): out.append(self.statement())
        return out

    def statement(self):
        kind, value = self.tokens[self.i]
        if value == '{' and kind == 'op': return ('block', self.block())
        if kind == 'id':
            if value == 'if':
                self.i += 1; self.take('('); c = self.expression(); self.take(')')
                then = self.block()
                other = (self.block() if self.peek() != 'if' else [self.statement()]) if self.accept('else') else []
                return ('if', c, then, other)
            if value == 'while':
                self.i += 1; self.take('('); c = self.expression(); self.take(')')
                return ('while', c, [] if self.accept(';') else self.block())
            if value == 'do':
                self.i += 1; b = self.block(); self.take('while'); self.take('('); c = self.expression(); self.take(')'); self.take(';')
                return ('dowhile', b, c)
            if value == 'for':
                self.i += 1; self.take('(')
                def after(): return self.tokens[self.i][1].startswith('il2cpp_in_') and self.tokens[self.i + 1][1] == ';'
                a = None if self.peek() == ';' else self.expression(); self.take(';')
                while after(): self.i += 2  # marks of try blocks
                c = None if self.peek() == ';' else self.expression(); self.take(';')
                while after(): self.i += 2
                b = None if self.peek() == ')' else self.expression(); self.take(')')
                return ('for', a, c, b, [] if self.accept(';') else self.block())
            if value == 'switch':
                self.i += 1; self.take('('); e = self.expression(); self.take(')')
                return ('switch', e, self.block())
            if value == 'case': self.i += 1; e = self.expression(); self.take(':'); return ('case', e)
            if value == 'default' and self.tokens[self.i + 1][1] == ':': self.i += 2; return ('default',)
            if value == 'goto': self.i += 1; n = self.take(); self.take(';'); return ('goto', n)
            if value in ('break', 'continue') and self.tokens[self.i + 1][1] == ';': self.i += 2; return (value,)
            if value == 'return':
                self.i += 1
                e = None if self.peek() == ';' else self.expression()
                self.take(';')
                return ('return', e)
            if self.tokens[self.i + 1][1] == ':' and self.tokens[self.i + 1][0] == 'op': self.i += 2; return ('label', value)
        if self.accept(';'): return ('block', [])
        e = self.expression(); self.take(';')
        return ('expr', e)

    # ---- expressions ----------------------------------------------------------------------------
    def expression(self):
        e = self.assignment()
        if self.peek() != ',': return e
        items = [e]
        while self.accept(','): items.append(self.assignment())
        return ('comma', items)

    def assignment(self):
        left = self.binary(0)
        if self.accept('?'):
            a = self.assignment(); self.take(':')
            return ('cond', left, a, self.assignment())
        if self.tokens[self.i][0] == 'op' and self.tokens[self.i][1] in ASSIGN:
            op = self.take()
            return ('assign', op, left, self.assignment())
        return left

    def binary(self, level):
        if level == len(LEVELS): return self.unary()
        left = self.binary(level + 1)
        while self.tokens[self.i][0] == 'op' and self.tokens[self.i][1] in LEVELS[level]:
            op = self.take()
            left = ('bin', op, left, self.binary(level + 1))
        return left

    def cast(self):
        if self.peek() != '(' or not self.is_type(1): return None
        k = 2
        while self.tokens[self.i + k][1] == '*': k += 1
        suffix = ''
        if self.tokens[self.i + k][1] == '[':  # (undefined1 [16])
            while self.tokens[self.i + k][1] == '[': suffix += '[%s]' % self.tokens[self.i + k + 1][1]; k += 3
        elif self.tokens[self.i + k][1] == '(' and self.tokens[self.i + k + 1][1] == '*':  # (undefined1 (*) [16])
            k += 3; suffix = '*'
            while self.tokens[self.i + k][1] == '[': suffix = '[%s]' % self.tokens[self.i + k + 1][1] + suffix; k += 3
        if self.tokens[self.i + k][1] != ')': return None
        kind, value = self.tokens[self.i + k + 1]
        if kind == 'op' and value not in ('(', '*', '&', '-', '!', '~', '++', '--') or kind == 'end': return None
        text = ''.join(t[1] for t in self.tokens[self.i + 1:self.i + k]) if not suffix else self.tokens[self.i + 1][1] + suffix
        self.i += k + 1
        return text

    def unary(self):
        t = self.cast()
        if t is not None and t.startswith('to_'): return ('call', ('id', 'il2cpp_' + t), [self.unary()])
        if t is not None: return ('cast', t, self.unary())
        if self.tokens[self.i][0] == 'op' and self.tokens[self.i][1] in ('-', '!', '~', '*', '&', '+', '++', '--'):
            op = self.take()
            return ('un', op, self.unary())
        return self.postfix()

    def postfix(self):
        kind, value = self.tokens[self.i]
        self.i += 1
        if kind == 'op' and value == '(': e = self.expression(); self.take(')')
        elif kind in ('id', 'num', 'str', 'chr'): e = (kind, value)
        else: raise ParseError('unexpected %r near %s' % (value, ' '.join(t[1] for t in self.tokens[max(0, self.i - 8):self.i + 5])))
        while True:
            if self.accept('('):
                args = []
                while not self.accept(')'): args.append(self.assignment()); self.accept(',')
                e = ('call', e, args)
            elif self.accept('['): i = self.expression(); self.take(']'); e = ('index', e, i)
            elif self.accept('.'): e = ('dot', e, self.take())
            elif self.accept('->'): e = ('arrow', e, self.take())
            elif self.peek() in ('++', '--'): e = ('post', self.take(), e)
            else: return e
