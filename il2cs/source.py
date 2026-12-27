"""Writes complete C# files: declarations from the metadata, bodies from the lifted functions. Uses several processes."""
import collections
import glob
import json
import os
import re
import sys
import traceback
from concurrent.futures import ProcessPoolExecutor
from .clean import Cleaner, called, dropped, rewrite, strip_cast, walk
from .cparse import ParseError, Parser
from .flow import Normal, everything
from .inlined import Constructor, Constructors
from .lift import Lift
from .lower import Lower, Unsupported
from .names import Names
from .program import Program
from .tidy import Tidy
from .world import Function, World, cname
from .write import Writer

STATE = {}


def start(binary, metadata, native, bodies, assemblies=(), compiled=()):
    sys.setrecursionlimit(20000)
    w = World(Program(binary, metadata), native)
    w.chosen = {i for i, image in enumerate(w.m.images) if w.m.string(image.name)[:-4] in assemblies}
    w.extra = helpers(bodies)
    w.finals = finals(w, bodies)
    w.corrections = os.path.join(os.path.dirname(os.path.abspath(bodies)), 'patches')
    w.patches = corrections(w.corrections)
    names = Names(w)
    w.imports = imports(w, bodies)
    w.natives = natives(w, names, w.imports)
    where = constructors(w, bodies)

    def make(index):
        if index not in where: return None
        at, item = where[index]
        with open(bodies, 'rb') as f:
            f.seek(at)
            l = lifted(w, names, item, json.loads(f.readline())['c'])
        return Constructor(l) if l.param else None
    w.constructors = Constructors(w, names, make)
    STATE.update(world=w, names=names, bodies=bodies, compiled=compiled)
    STATE.pop('library', None)


def constructors(world, bodies):
    """{method: (position, item)} of all constructors with known code."""
    out, at = {}, 0
    with open(bodies, 'rb') as f:
        for line in f:
            here, at = at, at + len(line)
            if b'ctor' not in line[:400]: continue
            r = json.loads(line)
            if not r['c'] or 'ctor' not in r['name']: continue
            for item in items(world, r):
                if item[0] not in out or world.native.sharing(item) < world.native.sharing(out[item[0]][1]): out[item[0]] = (here, item)
    return out


def helpers(bodies):
    """{name: C text} of the unnamed functions that compilers split off."""
    out = {}
    with open(bodies, 'rb') as f:
        for line in f:
            if b'"name":"sub_' in line[:80]:
                r = json.loads(line)
                out[r['name']] = r['c']
    return out


def structured(body, result=None):
    """The same statements without 'return', or None: early exits become else branches, a returned value goes to 'result'."""
    out = []
    for i, s in enumerate(body):
        if s[0] == 'return':
            if (s[1] is None) != (result is None): return None
            return out + ([('expr', ('assign', '=', result, s[1]))] if result else [])
        if s[0] in ('while', 'dowhile', 'for', 'switch', 'try') and any(x[0] == 'return' for x in walk(s)): return None
        if s[0] in ('goto', 'label'): return None
        if s[0] == 'if' and any(x[0] == 'return' for x in walk(s)):
            ends = [bool(x) and x[-1][0] == 'return' for x in s[2:4]]
            rest = body[i + 1:]
            if ends[0] and not ends[1]: a, b = structured(s[2], result), structured(s[3] + rest, result)
            elif ends[1] and not ends[0]: a, b = structured(s[2] + rest, result), structured(s[3], result)
            else: a, b = structured(s[2], result), structured(s[3], result)
            if a is None or b is None: return None
            return out + [('if', s[1], a, b)]
        out.append(s)
    return out if result is None else None


def boolean(code):
    """A function that only fills the lowest byte of its result returns true or false."""
    def low(e):
        e = strip_cast(e)
        while e[0] == 'cast': e = e[2]
        if e[0] == 'call' and e[1] == ('id', 'CONCAT71'): return e[2][1]
        if e[0] == 'bin' and e[1] == '&' and e[3] == ('num', '0xffffffffffffff00'): return ('num', '0')
        return None
    rows = [s for s in walk(code) if s[0] == 'return']
    if not rows or any(s[1] is None or low(s[1]) is None for s in rows): return code
    return rewrite(code, lambda t: ('return', ('cast', 'ulonglong', ('cast', 'bool', low(t[1])))) if t[0] == 'return' and len(t) == 2 and t[1] is not None else t)


def split_tails(body, world):
    """Code that branches share although it creates different classes goes back into each branch."""
    out = []
    for i, s in enumerate(body):
        s = tuple(split_tails(x, world) if isinstance(x, list) else x for x in s)
        if s[0] == 'if' and s[2] and s[3]:
            def last(branch):
                e = branch[-1][1] if branch[-1][0] == 'expr' else ('',)
                if e[0] != 'assign' or e[1] != '=' or e[2][0] != 'id': return None
                v = e[3]
                while v[0] == 'cast': v = v[2]
                return (e[2], v) if v[0] == 'id' and world.globals.get(v[1], ('',))[0] == 'type' else None
            a, b, rest = last(s[2]), last(s[3]), body[i + 1:]
            if a and b and a[0] == b[0] and a[1] != b[1] and any(x[0] == 'call' and x[1] == ('id', 'il2cpp_object_new') and strip_cast(x[2][0]) == a[0] for x in walk(rest)) and not any(x[0] == 'label' for x in walk(rest)) and len(repr(rest)) < 6000:
                sides = [split_tails(branch[:-1] + rewrite(rest, lambda t, c=c: c[1] if t == c[0] else t), world) for branch, c in ((s[2], a), (s[3], b))]
                return out + [('if', s[1], *sides)]
        out.append(s)
    return out


def expand(world, f):
    """Puts the bodies of split-off code back where they are called."""
    name, returns, params, local, body = f
    local, count = list(local), [0]

    def inline(s):
        e = s[1]
        target = e[2] if e[0] == 'assign' and e[1] == '=' else None
        call = strip_cast(e[3]) if target else e
        n = called(call)
        if n not in world.extra or 'il2cpp_raise_IndexOutOfRangeException' in world.extra[n] and re.search(r'param_\d \* 0x', world.extra[n]): return [s]
        g = Parser(world.extra[n], world.names).function()
        args = call[2]
        if g[0] != 'void' and g[1] != 'void' and not target or len(g[2]) > len(args): return [s]
        code = Cleaner(None, world.runtime).run(g[4])
        if not target and not [x for x in code if x != ('return', None)]: return []  # only checks that C# does itself
        result = ('id', 'result') if target else None
        code = boolean(code) if target else code
        inner = structured(code, result)
        if inner is None or len(repr(inner)) > 12000 or any(x[0] == 'un' and x[1] == '&' and x[2][0] == 'id' and x[2][1] in {l[1] for l in g[3]} for x in walk(inner)): return [s]
        count[0] += 1
        own = list(g[3]) + ([(g[1], 'result', None)] if target else [])
        new = {x[1]: 'in%d_%s' % (count[0], x[1]) for x in list(g[2]) + own}
        for t, x in g[2]: local.append((t, new[x], None))
        for t, x, n_ in own: local.append((t, new[x], n_))
        inner = rewrite(inner, lambda t: ('id', new[t[1]]) if t[0] == 'id' and t[1] in new else t)
        after = [('expr', rewrite(e, lambda t: ('id', new['result']) if t == call else t))] if target else []
        return [('expr', ('assign', '=', ('id', new[x]), a)) for (t, x), a in zip(g[2], args)] + sweep(inner) + after

    def sweep(statements):
        out = []
        for s in statements:
            if s[0] == 'expr': out += inline(s)
            else: out.append(tuple(sweep(x) if isinstance(x, list) else x for x in s))
        return out
    return name, returns, params, local, sweep(split_tails(body, world))


FIRST_CALL = re.compile(r'\n +if\((\w+) == \w+\) \{([^{}]*?)\1 = \(code \*\) ?\w+\(& ?\w+\);\s*\}')


def import_table(p, text):
    """(library, entry point, calling convention, character set) from the block that compiled code runs before the first call into a native library. It fills in
    a small table: library and entry point (address and length each), convention, character set, size of the arguments."""
    def number(s):
        x = re.fullmatch(r'(?:& ?\w*?_([0-9a-f]{8,})|(?:0x([0-9a-f]+))|(\d+))', s.strip())
        return None if not x else int(x[1] or x[2], 16) if x[1] or x[2] else int(x[3])

    def string(address, size, wide):
        at = p.bin.at(address)
        if at is None or not 0 < size < 300: return None
        raw = p.bin.data[at:at + size * (2 if wide else 1)]
        try: s = raw.decode('utf-16-le' if wide else 'ascii')
        except UnicodeDecodeError: return None
        return s if s.isprintable() else None
    rows = sorted(((int(at, 16), number(value)) for at, value in re.findall(r'\w+_([0-9a-f]+) = ([^;]+);', text)), reverse=True)
    values = [v for _, v in rows]
    if len(values) < 6 or None in values[:6]: return None
    library, entry = string(values[0], values[1], True) or string(values[0], values[1], False), string(values[2], values[3], False)
    return (library, entry, values[4], values[5]) if library and entry else None


def imports(world, bodies):
    """{method: (library, entry point, calling convention, character set)} of the functions that live in native libraries."""
    p, out = world.p, {}
    known = {p.method_address(i): i for i, x in enumerate(world.m.methods) if x.flags & 0x2000 and p.method_address(i)}
    with open(bodies, 'rb') as f:
        for line in f:
            if b'(code *)' not in line: continue
            r = json.loads(line)
            index = known.get(int(r['address'], 16))
            head = FIRST_CALL.search(r['c']) if index is not None and r['c'] else None
            row = import_table(p, head[2]) if head else None
            if row: out[index] = row
    return out


def natives(world, names, found):
    """{(library, entry point): C name of the method} of the imported functions whose arguments pass through as they are."""
    def same(t):
        if t[0] == 'ptr': return same(t[1]) if t[1][0] == 'def' and world.is_value(t[1]) else True
        kind = world.primitive(t)
        if kind: return kind not in (2, 3, 14, 28)  # bool, char, string, object
        return world.is_value(t) and all(same(x[2]) for x in world.layout(t))
    out = {}
    for index, row in found.items():
        s = names.signature(index)
        if not (s.returns in (('prim', 1), ('prim', 2)) or same(s.returns)) or not all(same(x[0]) for x in s.params): continue
        name = out[row[:2]] = 'import_%d' % index  # a name of its own: the linker folds imported functions with the methods that only pass on to them
        returns, args = world.native.prototype(index, (), ())
        world.functions[name] = Function(name, returns, [t.lstrip('=') for t, _ in args], [(index, (), ())], world.m)
    return out


def direct(world, text):
    """Calls into native libraries that the C++ compiler put into the calling method, as calls of the imported method."""
    for m in list(FIRST_CALL.finditer(text)):
        row = import_table(world.p, m[2])
        name = world.natives.get(row[:2]) if row else None
        if not name: continue
        text, at = text.replace(m[0], ''), 0
        call = re.compile(r'\(\* ?%s\)\(' % m[1])
        while c := call.search(text, at):
            depth, i = 1, c.end()
            while depth: depth += {'(': 1, ')': -1}.get(text[i], 0); i += 1
            inner = text[c.end():i - 1]
            text = text[:c.start()] + name + '(' + inner + (',' if inner.strip() else '') + '(MethodInfo *) 0x0)' + text[i:]
            at = c.start() + len(name)
    return text


def finals(world, bodies):
    """{name: (number of finally blocks, C text that shows them)}"""
    path, count, out = re.sub(r'\.jsonl$', '', bodies) + '.finally.jsonl', collections.Counter(), {}
    for c in world.rows(world.folder, 'catches.tsv'): count[c[0]] += c[3] == 'finally'
    if not os.path.exists(path): return out
    with open(path, encoding='utf-8') as f:
        for line in f:
            r = json.loads(line)
            if r['c'] and count[r['address']]: out[cname(r['name'])] = count[r['address']], r['c']
    return out


def corrections(folder):
    """{function: [(kind, old text, new text)]} from <function>.patch files: corrections by hand for code that cannot be recovered as it is.
    A file has blocks '<<<<', old text, '====', new text, '>>>>'. '<<<< all' changes every place, '<<<< finally' the text that shows the finally blocks."""
    out = {}
    for path in glob.glob(os.path.join(glob.escape(folder), '*.patch')):
        with open(path, encoding='utf-8') as f: text = f.read().replace('\r\n', '\n')
        out[os.path.basename(path)[:-6]] = re.findall(r'^<<<<[ ]?(\w*)\n(.*?)\n?^====\n(.*?)\n?^>>>>', text, re.S | re.M)
    return out


def corrected(text, rows, final=False, names={}):
    if names and ('sub_' in text or 'runtime_' in text): text = re.sub(r'\b(?:sub|runtime)_[0-9A-F]+\b', lambda m: names.get(m[0], m[0]), text)
    for kind, old, new in rows:
        if (kind == 'finally') != final and kind != 'both': continue
        n = text.count(old)
        if not old or not n or n > 1 and kind != 'all': raise Unsupported('correction that fits %d times' % n, old[:100])
        text = text.replace(old, new)
    return text


def written(world, names, item, text):
    """The lines of a method that was completed by hand: <function>.cs next to the corrections, the constructor call in a first line '// : base(…)'.
    <function>.<method index>.cs is only for that method, where several share one function."""
    name = re.search(r'(\w+)\s*\(', text)
    path = next((p for p in (os.path.join(world.corrections, name[1] + end) for end in ('.%d.cs' % item[0], '.cs')) if os.path.exists(p)), '') if name and world.corrections else ''
    if not path: return None
    with open(path, encoding='utf-8') as f: lines = f.read().replace('\r\n', '\n').rstrip('\n').split('\n')
    first = ''
    if lines and re.match(r'// : (base|this)\(', lines[0]): first = lines.pop(0)[2:]
    return first, lines, [], set()


def lifted(world, names, item, text):
    """The statements of one function in their final form, or raises."""
    rows = world.patches.get((re.search(r'(\w+)\s*\(', text) or [None, None])[1], ())
    try: l, error = lifted_from(world, names, item, corrected(text, rows, False, world.renamed)), None
    except (Unsupported, ParseError, RecursionError) as e: l, error = None, e
    name = l.low.name if l else (re.search(r'(\w+)\s*\(', text) or [None, None])[1]
    if name not in world.finals: 
        if error: raise error
        return l
    count, shown = world.finals[name]
    if l and sum(s.k == 'foreach' for s in everything(l.body)) >= count: return l  # nothing is missing
    try:
        l = lifted_from(world, names, item, corrected(shown, rows, True, world.renamed))
        l.marked = True
        return l
    except (Unsupported, ParseError, RecursionError) as e: raise Unsupported('finally block: ' + str(error or e), getattr(error or e, 'detail', ''))


def whole_results(f, body):
    """A result that was first taken for a bool and is then put together with the rest of its register: CONCAT71(extraout_var, b) is what the call returned."""
    seen = {}
    for x in walk(body):
        if x[0] == 'call' and x[1] == ('id', 'CONCAT71') and strip_cast(x[2][0])[0] == 'id' and strip_cast(x[2][0])[1].startswith('extraout_') and strip_cast(x[2][1])[0] == 'id':
            seen.setdefault(strip_cast(x[2][1]), []).append(x)
    for b, rows in seen.items():
        sets = [x[3] for x in walk(body) if x[0] == 'assign' and x[2] == b]
        if not sets or not all(x[0] == 'call' for x in sets) or sum(x == b for x in walk(body)) != len(sets) + sum(x in rows for x in walk(body)): continue
        body = rewrite(body, lambda t: b if t in rows else t)
        f = f[:3] + ([('undefined8',) + tuple(d[1:]) if d[1] == b[1] else d for d in f[3]],) + tuple(f[4:])
    return f, body


class Plain:
    """The original with all its checks and jumps, only read, not rewritten."""
    def __init__(self, low, start): self.low, self.start = low, start


def plain(world, names, item, text):
    try:
        f = Parser(text, world.names).function()
        body = Cleaner((lambda kind, n: world.generic_name(item, kind, n)) if item[1] or item[2] else None, world.runtime).run(f[4], True)
        f, body = whole_results(f, body)
        f = f[:3] + (list(f[3]) + sorted({('Object*', x[3][1], None) for x in walk(body) if x[0] == 'try'}), body)
        low = Lower(world, expand(world, f), names)
        return Plain(low, Normal().body(low.statements(low.body)))
    except (Unsupported, ParseError, RecursionError, KeyError, IndexError, StopIteration, AttributeError): return None


def lifted_from(world, names, item, text):
    if world.natives and '(code *)' in text: text = direct(world, text)
    f = Parser(text, world.names).function()
    body = Cleaner((lambda kind, n: world.generic_name(item, kind, n)) if item[1] or item[2] else None, world.runtime).run(f[4])
    gone = dropped(f[4], body) if getattr(world, 'checking', False) else None
    f, body = whole_results(f, body)
    f = f[:3] + (list(f[3]) + sorted({('Object*', x[3][1], None) for x in walk(body) if x[0] == 'try'}), body)
    names.stand_in(item)
    l = Lift(world, names, item, expand(world, f))
    if getattr(world, 'checking', False): l.plain = plain(world, names, item, text)
    Tidy(l)
    if gone and not getattr(l, 'lost', None): l.lost = gone
    return l


def lift(world, names, item, text):
    """(constructor call, lines, field initialisers at the start of the lines, members it needs access to) of one function, or raises."""
    ready = written(world, names, item, text)
    if ready: return ready
    w = Writer(lifted(world, names, item, text))
    first, lines = w.body('')
    return first, lines, w.inits, w.reach


def chunk(rows):
    """Lifts functions given by their position in the file of bodies."""
    out = []
    with open(STATE['bodies'], 'rb') as f:
        for at, item in rows:
            f.seek(at)
            r = json.loads(f.readline())
            try: result = lift(STATE['world'], STATE['names'], item, r['c'])
            except (Unsupported, ParseError) as e: out.append((item[0], r['name'], None, str(e))); continue
            except RecursionError: out.append((item[0], r['name'], None, 'too deep')); continue
            except Exception as e:
                tb = traceback.extract_tb(e.__traceback__)[-1]
                out.append((item[0], r['name'], None, 'crash: %s in %s:%d' % (str(e)[:60], tb.name, tb.lineno))); continue
            out.append((item[0], r['name'], result, ''))
    return out


def check(rows):
    """Runs functions as they were decompiled and as they were recovered (or compiled again) and compares what they do."""
    from . import ilrun, verify
    if STATE.get('compiled') and 'library' not in STATE: STATE['library'] = ilrun.Library(STATE['world'], STATE['names'], STATE['compiled'])
    out, w = [], STATE['world']
    w.checking = True
    with open(STATE['bodies'], 'rb') as f:
        for at, item, seeds in rows:
            f.seek(at)
            r = json.loads(f.readline())
            try:
                l = lifted(w, STATE['names'], item, r['c'])
                shown = verify.snapshot(l.body)
                text = Writer(l)
                text.body('')
                l.body = shown
            except (Unsupported, ParseError, RecursionError): continue
            except Exception as e: out.append((item[0], r['name'], [('unknown: not written, %s: %s' % (type(e).__name__, str(e)[:80]), 1, 0)])); continue
            seen, first = collections.Counter(), {}
            if text.never and not written(w, STATE['names'], item, r['c']): seen['differs: casts %s to %s, which never works' % tuple(map(STATE['names'].type, text.never[0]))] = 1; first[next(iter(seen))] = 0; seeds = 0
            for seed in range(seeds):
                try: x = ilrun.compare(STATE['library'], l, item, seed) if STATE.get('compiled') else verify.compare(w, l, seed)
                except verify.Differs as e: x = 'differs: ' + str(e)
                except verify.Stop as e: x = 'unknown: ' + str(e)
                except Exception as e:
                    tb = traceback.extract_tb(e.__traceback__)[-1]
                    x = 'unknown: crash %s in %s:%d' % (str(e)[:60], tb.name, tb.lineno)
                seen[x] += 1
                first.setdefault(x, seed)
            out.append((item[0], r['name'], [(k, n, first[k]) for k, n in seen.most_common()]))
    return out


def check_all(paths, assemblies, output, seeds=16, workers=6, only=None, compiled=()):
    """Compares every recovered function with the original and writes the differences to a table. 'compiled' has the files made from the C# code, if they are to be compared."""
    paths = (*paths, tuple(sorted(assemblies)), tuple(compiled))
    start(*paths)
    rows = [r for r in wanted(STATE['world'], paths[3], assemblies) if not only or re.search(only, r[3])]
    rows.sort(key=lambda r: -r[1])
    chunks = [c for c in ([(r[0], r[2], seeds) for r in rows[i::workers * 12]] for i in range(workers * 12)) if c]
    result = []
    with ProcessPoolExecutor(workers, initializer=start, initargs=paths) as pool:
        for part in pool.map(check, chunks): result += part
    count = collections.Counter()
    with open(output, 'w', encoding='utf-8', newline='\n') as f:
        for index, name, seen in sorted(result):
            bad = next((x for x in seen if x[0].startswith('differs')), None)
            good = sum(n for x, n, _ in seen if x.startswith('same'))
            other = next((x for x in seen if x[0].startswith('unknown')), None)
            kind, x = ('differs', bad) if bad else ('same', None) if good else ('unknown', other)
            count[kind] += 1
            f.write('%d\t%s\t%s\t%d\t%s\n' % (index, name, kind, good, '%s\t%d\t%d' % (x[0].split(': ', 1)[1].replace('\t', ' ').replace('\n', ' '), x[1], x[2]) if x else ''))
    return count


def items(world, r):
    """The methods a decompiled function is the source of, with type parameters where the code works for all types."""
    m = world.m
    if 'method' in r:
        fn = world.functions.get('shared_' + r['address'])
        rows = [x for x in fn.items if x[0] == r['method']] if fn else []
        found = [min(rows, key=world.native.preference) if rows else (r['method'], (), ())]
    else:
        fn = world.functions.get(cname(r['name']))
        if fn is None or fn.shared: return []
        found = [min(fn.items, key=world.native.sharing)]
    out = []
    for index, cls, own in found:
        x = m.methods[index]
        names = world.variables(m.types[x.declaring].container), world.variables(x.container)
        cls, own = (tuple(v if i >= len(given) or given[i] == ('prim', 28) else given[i] for i, v in enumerate(vs)) for vs, given in zip(names, (cls, own)))
        out.append((index, cls, own))
    return out


def wanted(world, bodies, assemblies, others=None):
    """[(position, size, item)] of the functions whose methods belong to the chosen assemblies."""
    m, rows, at = world.m, [], 0
    chosen = {i for i, image in enumerate(m.images) if m.string(image.name)[:-4] in assemblies}
    with open(bodies, 'rb') as f:
        for line in f:
            here, at = at, at + len(line)
            r = json.loads(line)
            if not r['c']: continue
            for item in items(world, r):
                if world.p.type_image[m.methods[item[0]].declaring] in chosen and m.methods[item[0]].iflags & 3 != 3 and item[0] not in world.imports: rows.append((here, len(line), item, r['name']))
    best = {}
    for r in rows: best.setdefault(r[2][0], []).append(r)
    if others is not None:  # further instances of generic methods, for the case that the first one cannot be read
        for i, x in best.items(): others[i] = sorted(x, key=lambda r: world.native.sharing(r[2]))[1:]
    return [min(x, key=lambda r: world.native.sharing(r[2])) for x in best.values()]


def lift_all(paths, assemblies, workers=6, report=None):
    """{method index: (constructor call, lines) or an error text}"""
    paths = (*paths, tuple(sorted(assemblies)))
    bodies = paths[3]
    start(*paths)
    w = STATE['world']
    others = {}
    rows = wanted(w, bodies, assemblies, others)
    rows.sort(key=lambda r: -r[1])
    chunks, load = [[] for _ in range(workers * 12)], 0
    for i, r in enumerate(rows): chunks[i % len(chunks)].append((r[0], r[2]))
    done, errors = {}, []
    with ProcessPoolExecutor(workers, initializer=start, initargs=paths) as pool:
        for part in pool.map(chunk, chunks):
            for index, name, result, error in part:
                if result: done.setdefault(index, result)
                else: errors.append((index, name, error))
        for _ in range(4):
            again = [(others[e[0]].pop(0), e) for e in errors if others.get(e[0])]
            if not again: break
            again = {r[2][0]: (r, e) for r, e in again}
            parts = [[] for _ in range(workers * 4)]
            for i, (r, _) in enumerate(again.values()): parts[i % len(parts)].append((r[0], r[2]))
            for part in pool.map(chunk, [x for x in parts if x]):
                for index, _, result, _ in part:
                    if result: done.setdefault(index, result); errors.remove(again[index][1])
    for index, name, error in errors: done.setdefault(index, error)
    if report:
        with open(report, 'w', encoding='utf-8', newline='\n') as f:
            for index, name, error in sorted(errors): f.write('%d\t%s\t%s\n' % (index, name, error))
    return w, done, collections.Counter(re.sub(r'[0-9A-Fa-f]{6,}|\d+', '#', e) for _, _, e in errors)


def initialisers(world, done):
    """({class: {field: text}}, {method: lines that moved to the fields}) from what all constructors of a class do first."""
    m, texts, moved = world.m, {}, {}
    for i, t in enumerate(m.types):
        rows = [k for k in range(t.methodStart, t.methodStart + t.methodCount) if m.string(m.methods[k].name) in ('.ctor', '.cctor')] if t.methodCount else []
        for name in ('.ctor', '.cctor'):
            mine = [k for k in rows if m.string(m.methods[k].name) == name]
            if not mine or any(k not in done or isinstance(done[k], str) for k in mine): continue
            mine = [k for k in mine if not done[k][0].startswith(' : this(')]
            if not mine: continue
            same = done[mine[0]][2]
            for k in mine[1:]: same = [a for a, b in zip(same, done[k][2]) if a == b] if same[:1] == done[k][2][:1] else []
            for k in mine:
                n = next((n for n, (a, b) in enumerate(zip(same, done[k][2])) if a != b), min(len(same), len(done[k][2])))
                same = same[:n]
            if name == '.cctor' and (not t.flags & 0x100000 or len(same) != len(done[mine[0]][1])): continue  # an explicit static constructor runs at another time
            if not same: continue
            texts.setdefault(i, {}).update(same)
            for k in mine: moved[k] = len(same)
    return texts, moved


PRIVATE = """using System;
using System.Reflection;

namespace Il2cs
{
    /// <summary>Reaches fields of libraries that C# code cannot name. The compiled game used them directly, because the library's own code had been copied into it.</summary>
    internal static class Private
    {
        const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static | BindingFlags.DeclaredOnly;

        static FieldInfo Find(Type type, string name)
        {
            for (Type t = type; t != null; t = t.BaseType)
            {
                FieldInfo field = t.GetField(name, All);
                if (field != null) return field;
            }
            throw new MissingFieldException(type.FullName, name);
        }

        public static T Get<T>(Type type, string name) { return (T)Find(type, name).GetValue(null); }
        public static T Get<T>(object owner, string name) { return (T)Find(owner.GetType(), name).GetValue(owner); }
        public static void Set<T>(Type type, string name, T value) { Find(type, name).SetValue(null, value); }
        public static void Set<T>(object owner, string name, T value) { Find(owner.GetType(), name).SetValue(owner, value); }

        public static void Set<S, T>(ref S owner, string name, T value) where S : struct
        {
            object box = owner;
            Find(typeof(S), name).SetValue(box, value);
            owner = (S)box;
        }

        public static S With<S, T>(S owner, string name, T value) where S : struct
        {
            Set<S, T>(ref owner, name, value);
            return owner;
        }
    }
}
"""


def write(world, done, assemblies, output):
    """Writes one file per top level type."""
    from .outline import Outline
    m, p = world.m, world.p
    texts, moved = initialisers(world, done)
    names = Names(world)

    def body(index, pad):
        r = done.get(index)
        if r is None or isinstance(r, str):
            x = m.methods[index]
            if r is None and m.string(x.name) == '.ctor' and not x.paramCount and p.outer is not None and not p.method_address(index): return '%s { }\n' % chain(x.declaring)  # an empty function that many methods share
            return '%s { throw null; } // unfinished%s\n' % (chain(x.declaring) if m.string(x.name) == '.ctor' else '', ': ' + r if r else '')
        first, lines = r[0], r[1][moved.get(index, 0):]
        return '%s\n%s{\n%s%s}\n' % (first, pad, ''.join(pad + x + '\n' for x in lines), pad)

    def chain(index):
        """What a constructor without a body still has to say to the base class."""
        t = m.types[index]
        if t.bits & 1 or t.flags & 0x20 or t.parent < 0 or t.flags & 0x180 == 0x180: return ''
        up = world.parent(('def', index, tuple(world.variables(t.container))))
        d = world.definition(up)
        rows = [i for i in range(d.methodStart, d.methodStart + d.methodCount) if m.string(m.methods[i].name) == '.ctor' and m.methods[i].flags & 7 != 1] if d else []
        if not rows or any(not m.methods[i].paramCount for i in rows): return ''
        return ' : base(%s)' % ', '.join('default(%s)' % names.type(x[0]) for x in names.signature(rows[0], up[2]).params)

    def silent(index):
        """Constructors that C# adds by itself."""
        r = done.get(index)
        return r is not None and not isinstance(r, str) and not r[0] and len(r[1]) == moved.get(index, 0)
    needed = set().union(*(r[3] for r in done.values() if not isinstance(r, str)))
    out, files = Outline(p, body, texts, silent, needed if done else None, chain if done else None), 0
    out.imports = getattr(world, 'imports', {})
    out.loose = {i for i in range(len(m.types)) if done and p.type_image[i] in getattr(world, 'scrambled', ())}
    for image in m.images:
        name = m.string(image.name)[:-4]
        if name not in assemblies: continue
        folder, taken, secret = os.path.join(output, name), set(), False
        os.makedirs(folder, exist_ok=True)
        for old in os.listdir(folder):
            if old.endswith('.cs'): os.remove(os.path.join(folder, old))
        with open(os.path.join(folder, 'AssemblyAccess.cs'), 'w', encoding='utf-8', newline='\n') as f:  # inlined code reaches into other assemblies
            f.write(''.join('[assembly: System.Runtime.CompilerServices.InternalsVisibleTo("%s")]\n' % x for x in sorted(assemblies) if x != name))
        for i in range(image.typeStart, image.typeStart + image.typeCount):
            if m.types[i].declaring >= 0 or m.string(m.types[i].name) == '<Module>': continue
            base = re.sub(r'[^\w.\-]', '_', p.full_name(i).split('<')[0])[:110]
            file, n = base, 2
            while file.lower() in taken: file, n = '%s_%d' % (base, n), n + 1
            taken.add(file.lower()); files += 1
            text = out.file(i)
            secret = secret or 'Il2cs.Private.' in text
            with open(os.path.join(folder, file + '.cs'), 'w', encoding='utf-8', newline='\n') as f: f.write(text)
        if secret:
            with open(os.path.join(folder, 'Il2cs.Private.cs'), 'w', encoding='utf-8', newline='\n') as f: f.write(PRIVATE)
    return files
