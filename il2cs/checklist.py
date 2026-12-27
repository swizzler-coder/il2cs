"""Accounts for every method of the chosen assemblies, so nothing is lost silently.

States: body (decompiled), shared (same machine code as another method), abstract, external, stripped (compiler kept no code),
        failed (decompiler error) and missing (should have a body but none was written)."""
import collections
import json


def build(program, assemblies, bodies, output):
    m, got, failed = program.meta, {}, {}
    with open(bodies, encoding='utf-8') as f:
        for line in f:
            r = json.loads(line)
            (got if r['c'] else failed)[int(r['address'], 16)] = r['error']
    instances = collections.defaultdict(list)
    for a, index, _, _ in program.generic_methods(): instances[index].append(a)
    counts, first = collections.Counter(), {}
    with open(output, 'w', encoding='utf-8', newline='\n') as f:
        f.write('state\tassembly\taddress\tmethod\n')
        for i, x in enumerate(m.methods):
            name = m.string(m.images[program.type_image[x.declaring]].name)[:-4]
            if name not in assemblies: continue
            a = program.method_address(i)
            places = [a] if a else instances[i]
            if x.flags & 0x400: state = 'abstract'
            elif x.flags & 0x2000 or x.iflags & 0x1000: state = 'external'
            elif not places: state = 'stripped' if x.container < 0 and m.types[x.declaring].container < 0 else 'stripped generic'
            elif any(p in got for p in places):
                hit = next(p for p in places if p in got)
                state = 'shared' if hit in first else 'body'
                first.setdefault(hit, i)
            elif any(p in failed for p in places): state = 'failed'
            else: state = 'missing'
            counts[name, state] += 1
            f.write('%s\t%s\t%X\t%s.%s\n' % (state, name, places[0] if places else 0, program.full_name(x.declaring), m.string(x.name)))
    return counts
