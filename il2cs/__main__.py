"""il2cs: recover C# from Unity IL2CPP games you own.   

list     show the assemblies
outline  write C# declarations
native   write types and symbols for Ghidra
reference  write a reference assembly of everything outside the chosen assemblies
source   write complete C# (needs --native and --bodies)
check    list the state of every method (needs --bodies)
verify   compare the recovered code with the original on made-up data (needs --native and --bodies)
"""
import argparse, glob, os, re, sys
from .outline import Outline, generated
from .checklist import build
from .native import Native
from .program import Program


def locate(folder):
    binary = os.path.join(folder, 'GameAssembly.dll')
    found = glob.glob(os.path.join(glob.escape(folder), '*_Data', 'il2cpp_data', 'Metadata', 'global-metadata.dat'))
    if not os.path.exists(binary) or not found: sys.exit('no IL2CPP game found in ' + folder)
    return binary, found[0]


def main():
    a = argparse.ArgumentParser(prog='il2cs', description=__doc__)
    a.add_argument('command', choices=['outline', 'list', 'native', 'reference', 'source', 'check', 'verify'])
    a.add_argument('game'); a.add_argument('output', nargs='?')
    a.add_argument('--assembly', action='append')
    a.add_argument('--native', help='folder written by the native command')
    a.add_argument('--workers', type=int, default=6)
    a.add_argument('--bodies', help='output of Il2csDecompile.java')
    a.add_argument('--compiled', action='append', help='verify: a library that was compiled from the written C#; compares that instead')
    a.add_argument('--seeds', type=int, default=8, help='verify: how often each method runs')
    o = a.parse_args()
    if o.command == 'source':
        from .source import lift_all, write
        w, done, errors = lift_all((*locate(o.game), o.native, o.bodies), set(o.assembly or []), o.workers, os.path.join(o.output, 'unfinished.tsv') if os.makedirs(o.output, exist_ok=True) is None else None)
        files = write(w, done, set(o.assembly or []), o.output)
        good = sum(not isinstance(x, str) for x in done.values())
        print('%d files, %d of %d methods written' % (files, good, len(done)))
        for k, n in errors.most_common(40): print('%5d  %s' % (n, k))
        return
    if o.command == 'verify':
        from .source import check_all
        if not (o.output and o.native and o.bodies and o.assembly): a.error('an output file, --native, --bodies and --assembly are needed')
        count = check_all((*locate(o.game), o.native, o.bodies), set(o.assembly), o.output, o.seeds, o.workers, None, tuple(o.compiled or ()))
        print(', '.join('%d %s' % (n, k) for k, n in count.most_common()))
        return
    program = Program(*locate(o.game))
    m = program.meta
    if o.command == 'list':
        for image in m.images: print('%6d types  %s' % (image.typeCount, m.string(image.name)))
        return
    if not o.output: a.error('an output folder is needed')
    if o.command == 'native':
        print('functions %d, wanted %d, types %d, globals %d' % Native(program).export(o.output, set(o.assembly or [])))
        return
    if o.command == 'reference':
        from .assembly import Writer
        w = Writer(program, [i for i, image in enumerate(m.images) if m.string(image.name)[:-4] not in (o.assembly or [])])
        data = w.build()
        with open(o.output, 'wb') as f: f.write(data)
        print('%d types, %d bytes' % (len(w.types), len(data)))
        return
    if o.command == 'check':
        for (name, state), n in sorted(build(program, set(o.assembly or []), o.bodies, o.output).items()): print('%6d %-17s %s' % (n, state, name))
        return
    out, wanted = Outline(program), set(o.assembly or [])
    for image in m.images:
        name = m.string(image.name)[:-4]
        if wanted and name not in wanted: continue
        folder, taken, count = os.path.join(o.output, name), set(), 0
        os.makedirs(folder, exist_ok=True)
        for i in range(image.typeStart, image.typeStart + image.typeCount):
            if m.types[i].declaring >= 0 or generated(m.string(m.types[i].name)): continue
            base = re.sub(r'[^\w.\-]', '_', program.full_name(i).split('<')[0])[:110]
            file, n = base, 2
            while file.lower() in taken: file, n = '%s_%d' % (base, n), n + 1
            taken.add(file.lower()); count += 1
            with open(os.path.join(folder, file + '.cs'), 'w', encoding='utf-8', newline='\n') as f: f.write(out.file(i))
        print('%5d files  %s' % (count, name))


if __name__ == '__main__': main()
