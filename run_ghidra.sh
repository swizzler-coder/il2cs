#!/bin/sh
# usage: run_ghidra.sh apply|decompile <game folder> <work folder> [threads] [output] [name filter]
# GHIDRA and JAVA_HOME must point at a Ghidra install and a matching JDK. IL2CS_MEMORY sets the heap size (default 4G).
here=$(cd "$(dirname "$0")" && { pwd -W 2>/dev/null || pwd; })
mkdir -p "$3/project"
ghidra() {
  "$JAVA_HOME/bin/java" "-Xmx${IL2CS_MEMORY:-4G}" -Djava.system.class.loader=ghidra.GhidraClassLoader -Dfile.encoding=UTF8 \
    -Xshare:off -XX:+UseCompactObjectHeaders --enable-native-access=ALL-UNNAMED -Djava.awt.headless=true \
    -cp "$GHIDRA/Ghidra/Framework/Utility/lib/Utility.jar" ghidra.Ghidra ghidra.app.util.headless.AnalyzeHeadless "$@"
}
if [ "$1" = apply ]; then
  ghidra "$3/project" il2cs -import "$2/GameAssembly.dll" -overwrite -noanalysis -scriptPath "$here/ghidra" -postScript Il2csApply.java "$3/native"
else
  ghidra "$3/project" il2cs -process GameAssembly.dll -noanalysis -readOnly -scriptPath "$here/ghidra" -postScript Il2csDecompile.java "$3/native" "${5:-$3/bodies.jsonl}" "${4:-4}" ${6:+"$6"}
fi
