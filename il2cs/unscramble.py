"""New names for code whose author had the names scrambled. There a class, a field and a method may all be called 'a', methods may differ
only in what they return, and an interface method may be written under any name: the runtime does not mind, C# does."""
import re

SCRAMBLED = re.compile(r'[a-z][a-z0-9]{0,2}')
ACCESSOR = re.compile(r'(?:.*\.)?(get|set)_(\w+)')


def short(name): return bool(SCRAMBLED.fullmatch(name.split('`')[0]))


def scrambled(p):
    """The images in which many classes without a namespace have names of one to three letters."""
    m, out = p.meta, set()
    for k, image in enumerate(m.images):
        rows = [t for t in m.types[image.typeStart:image.typeStart + image.typeCount] if t.declaring < 0]
        if sum(not m.string(t.ns) and short(m.string(t.name)) for t in rows) >= 10: out.add(k)
    return out


class Groups:
    """Methods that have to share one name, because one overrides or implements the other."""
    def __init__(self): self.up = {}

    def top(self, i):
        while self.up.get(i, i) != i: i = self.up[i]
        return i

    def join(self, a, b): self.up[self.top(a)] = self.top(b)


def rename(world):
    p, m, native = world.p, world.m, world.native
    images = world.scrambled = scrambled(p)
    if not images: return
    types = [i for i in range(len(m.types)) if p.type_image[i] in images]
    mine = set(types)

    # classes and type parameters
    deep = {}
    for i in types:
        t, name = m.types[i], m.string(m.types[i].name)
        depth, at = 0, p.outer(i)
        while at is not None: depth, at = depth + 1, p.outer(at)
        deep[i] = depth
        if short(name): m.types[i] = t._replace(name=m.named('CNQR'[min(depth, 3)] + 'x' * (depth - 3) + '_' + name))
    for i in sorted(types, key=deep.get):
        t = m.types[i]
        if t.container >= 0:
            outer = p.outer(i)
            c = m.genericContainers[t.container]
            above = m.genericContainers[m.types[outer].container] if outer is not None and m.types[outer].container >= 0 else None
            for k in range(c.count):
                g = m.genericParams[c.start + k]
                name = m.string(m.genericParams[above.start + k].name) if above and k < above.count else 'T_' + m.string(g.name) if short(m.string(g.name)) else None
                if name: m.genericParams[c.start + k] = g._replace(name=m.named(name))
        for k in range(t.methodStart, t.methodStart + t.methodCount) if t.methodCount else ():
            if m.methods[k].container < 0: continue
            c = m.genericContainers[m.methods[k].container]
            for n in range(c.start, c.start + c.count):
                g = m.genericParams[n]
                if short(m.string(g.name)): m.genericParams[n] = g._replace(name=m.named('U_' + m.string(g.name)))
    p._names.clear()

    # methods
    groups, explicit = Groups(), {}
    tables = {i: native.vtable(('def', i, ())) for i in types if m.types[i].vtableCount and not m.types[i].flags & 0x20}
    for i in types:
        t = m.types[i]
        for k in range(t.methodStart, t.methodStart + t.methodCount) if t.methodCount and not t.flags & 0x20 else ():
            x = m.methods[k]
            if x.flags & 0x140 != 0x40 or t.parent < 0: continue
            up = p.definition(p.type(t.parent))
            above = native.vtable(('def', up, ())) if up is not None else []
            if x.slot < len(above) and above[x.slot] >= 0: groups.join(k, above[x.slot])
    for i, table in tables.items():
        t = m.types[i]
        for row in m.interfaceOffsets[t.offsetStart:t.offsetStart + t.offsetCount] if t.offsetCount else ():
            face = p.definition(p.type(row.type))
            f = m.types[face]
            for k in range(f.methodStart, f.methodStart + f.methodCount) if f.methodCount else ():
                x = m.methods[k]
                if x.slot == 0xFFFF or x.flags & 0x10 or row.offset + x.slot >= len(table): continue
                does = table[row.offset + x.slot]
                if does < 0 or m.methods[does].declaring not in mine: continue
                if face in mine: groups.join(does, k)
                elif m.methods[does].declaring == i and m.string(m.methods[does].name) != m.string(x.name): explicit.setdefault(does, (row.type, m.string(x.name)))
    members = {}
    for i in types:
        t = m.types[i]
        for k in range(t.methodStart, t.methodStart + t.methodCount) if t.methodCount else (): members.setdefault(groups.top(k), []).append(k)

    def top_class(i):
        while m.types[i].parent >= 0:
            up = p.definition(p.type(m.types[i].parent))
            if up not in mine: break
            i = up
        return i
    taken = {}
    for i in types:
        t = m.types[i]
        for k in range(t.methodStart, t.methodStart + t.methodCount) if t.methodCount else (): taken.setdefault((top_class(i), m.string(m.methods[k].name)), set()).add(m.methods[k].paramCount)
    for top, rows in sorted(members.items(), key=lambda r: min(r[1])):
        if m.methods[top].declaring not in mine: continue  # it overrides a method of a library
        if len(rows) == 1 and rows[0] in explicit:
            face, name = explicit[rows[0]]
            m.methods[rows[0]] = m.methods[rows[0]]._replace(name=m.named(p.name(p.type(face)) + '.' + name)); continue
        name = m.string(m.methods[min(rows)].name)
        if not short(name): continue
        places, n = {top_class(m.methods[k].declaring) for k in rows}, 1
        count = m.methods[top].paramCount
        while any(count in taken.get((c, 'm_%s%s' % (name, n if n > 1 else '')), ()) for c in places): n += 1
        for c in places: taken.setdefault((c, 'm_%s%s' % (name, n if n > 1 else '')), set()).add(count)
        for k in rows: m.methods[k] = m.methods[k]._replace(name=m.named('m_%s%s' % (name, n if n > 1 else '')))

    # fields, properties, events
    for i in types:
        t = m.types[i]
        for rows, start, count, words in ((m.properties, t.propertyStart, t.propertyCount, ('setter',)), (m.events, t.eventStart, t.eventCount, ('add', 'remove'))):
            for k in range(start, start + count) if count else ():
                for word in words:
                    x = m.methods[t.methodStart + getattr(rows[k], word)] if getattr(rows[k], word) >= 0 else None
                    if x: m.parameters[x.paramStart + x.paramCount - 1] = m.parameters[x.paramStart + x.paramCount - 1]._replace(name=m.named('value'))
        hidden = m.string(t.name)[1:2] == '_'
        for k in range(t.fieldStart, t.fieldStart + t.fieldCount) if t.fieldCount else ():
            f = m.fields[k]
            if short(m.string(f.name)) and (hidden or p.type(f.type).attrs & 7 != 6): m.fields[k] = f._replace(name=m.named('f_' + m.string(f.name)))
        for rows, start, count, first in ((m.properties, t.propertyStart, t.propertyCount, 'getter'), (m.events, t.eventStart, t.eventCount, 'add')):
            for k in range(start, start + count) if count else ():
                name = m.string(rows[k].name)
                lead = getattr(rows[k], first)
                if short(name): rows[k] = rows[k]._replace(name=m.named('p_' + (m.string(m.methods[t.methodStart + lead].name) if lead >= 0 else name)))
