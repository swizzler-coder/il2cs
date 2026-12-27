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
| Methods written as C# | 7,604 (98.3%) |
| Compile errors in the 893 files | 0 |
| Recovered methods that differ from the original in the built-in comparison | 0 |
| The same comparison with the compiled C# instead | 7,584 agree, 16 differ, 4 cannot be compared |

The comparison runs each function twice on made-up data, once as Ghidra decompiled it and once as it was recovered (or compiled from the C#),
and compares calls, arguments, memory, results and exceptions. It does not start the game, and it does not prove that every case is right.
Methods that cannot be recovered yet are listed in `unfinished.tsv` and marked in the source.

| Unity | Metadata | State |
|---|---|---|
| 2021.3 to 6000.0 | 29, 31 | tested on 31 |
| 2018.4 | 24.1 | classes and fields work, function bodies are being worked on |

Only Windows x86-64 games (`GameAssembly.dll`). Encrypted metadata is not supported.

## Next
- The last differences between the compiled C# and the original
- Unity 2018 function bodies
- The remaining methods
- A Windows app, so that nobody needs the command line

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

## Rules
- Only use it on games you own, and follow their licence and your local law.
- Do not share a game's recovered code or files. This repository holds only the tool.
- It does not break encryption or copy protection.
