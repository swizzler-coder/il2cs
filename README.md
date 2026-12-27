# il2cs

An open decompiler for Unity games built with IL2CPP. It turns a game's compiled code back into readable C#, function bodies included.
It is meant for games you own: preservation, modding, fixing and personal ports.

IL2CPP turns a game's C# into machine code. The names, types and attributes stay in `global-metadata.dat`.
il2cs joins them with the machine code again, removes what IL2CPP added, and writes C# that a normal compiler accepts.

**Status: work in progress.** It is updated with every fix.

## Where it stands
Measured on one Unity 6000.0 game (metadata 31), three assemblies with 7,736 methods:

| | |
|---|---|
| Methods the tool writes as C# on its own | 7,624 (98.6%) |
| With corrections by hand for the rest (see below) | 7,736 (100%) |
| Compile errors in the 893 files | 0 |
| Built-in comparison of the recovered code with the original | 7,723 agree, 8 differ |
| The same comparison with the compiled C# instead | 7,694 agree, 32 differ, 5 cannot be compared |

The comparison runs each function twice on made-up data, once as Ghidra decompiled it and once as it was recovered (or compiled from the C#),
and compares calls, arguments, memory, results and exceptions. Many of the differences left are limits of the comparison itself, not wrong code. It does not start the game, and it does not prove that every case is right.
Methods that cannot be recovered yet are listed in `unfinished.tsv` and marked in the source.

| Unity | Metadata | State |
|---|---|---|
| 2021.3 to 6000.0 | 29, 31 | tested on 31 |
| 2018.4 | 24.1 | classes and fields work, function bodies are being worked on |

Only Windows x86-64 games (`GameAssembly.dll`). Encrypted metadata is not supported.

## Next
- The last differences between the compiled C# and the original
- Unity 2018 function bodies
- The methods that still need corrections by hand
- A Windows app, so that nobody needs the command line

## Corrections by hand
A method the tool cannot finish can be corrected in a folder `patches` next to the bodies file:
`<Function>.patch` replaces pieces of the decompiled text (`<<<<`, old text, `====`, new text, `>>>>`), `<Function>.cs` holds a complete C# body.
The comparison checks these methods like all others. Corrections contain a game's code, so they do not belong in this repository.

## Use
Needs Python 3.10 or newer. Function bodies also need [Ghidra](https://github.com/NationalSecurityAgency/ghidra) and a JDK that it accepts.

    # what is inside, and the classes without function bodies
    python -m il2cs list "path/to/game"
    python -m il2cs outline "path/to/game" outline --assembly Assembly-CSharp

    # complete C#: export names and types, let Ghidra decompile, then write the source
    python -m il2cs native "path/to/game" work/native --assembly Assembly-CSharp
    export GHIDRA=path/to/ghidra JAVA_HOME=path/to/jdk
    ./run_ghidra.sh apply "path/to/game" work
    ./run_ghidra.sh decompile "path/to/game" work
    python -m il2cs source "path/to/game" source --native work/native --bodies work/bodies.jsonl --assembly Assembly-CSharp

`python -m il2cs verify "path/to/game" differences.tsv --native work/native --bodies work/bodies.jsonl --assembly Assembly-CSharp` compares the
recovered code with the original. With `--compiled Assembly-CSharp.dll` it tests a library that was compiled from the written C#.

`python -m il2cs reference` writes a reference assembly of everything outside the chosen assemblies, which the C# can be compiled against.
Write the C# with the environment variable `IL2CS_STRIPPED=1` for that: a few members of Unity that the C# uses otherwise are missing from the game's own copy.

## Rules
- Only use it on games you own, and follow their licence and your local law.
- Do not share a game's recovered code or files. This repository holds only the tool.
- It does not break encryption or copy protection.
