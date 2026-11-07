"""Compile a native owner regression against an existing CMake object cache.

Usage: python3 tests/standalone/run_allocation_projection.py BASE_BUILD OUTPUT_DIR
Only the tested owner and main are replaced. This avoids requiring Criterion or
rebuilding the unchanged core. Build flags and native libraries come from CMake.
"""

import pathlib
import shlex
import subprocess
import sys

base = pathlib.Path(sys.argv[1]).resolve()
out = pathlib.Path(sys.argv[2]).resolve()
out.mkdir(parents=True, exist_ok=True)
root = pathlib.Path(__file__).resolve().parents[2]
flags = {}
for line in (base / "src/CMakeFiles/scip.dir/flags.make").read_text().splitlines():
    if " = " in line:
        k, v = line.split(" = ", 1)
        flags[k] = shlex.split(v)
link = shlex.split((base / "src/CMakeFiles/scip.dir/link.txt").read_text())
obj = out / "allocation_projection.o"
binary = out / "allocation_projection"
cc = next(
    line.split("=", 1)[1]
    for line in (base / "CMakeCache.txt").read_text().splitlines()
    if line.startswith("CMAKE_C_COMPILER:")
)
cmd = (
    [cc]
    + flags["C_DEFINES"]
    + ["-I" + str(root / "src"), "-I" + str(root / "tests")]
    + flags["C_INCLUDES"]
    + flags["C_FLAGS"]
)
cmd += ["-c", str(root / "tests/standalone/allocation_projection.c"), "-o", str(obj)]
subprocess.run(cmd, check=True)
new = []
for arg in link:
    if arg.endswith("/main.c.o") or arg.endswith("/nlhdlr_perspective.c.o"):
        continue
    if arg.startswith("-Wl,--dependency-file="):
        new.append("-Wl,--dependency-file=" + str(out / "allocation_projection.d"))
    elif arg.startswith(("CMakeFiles/", "../lib/")):
        new.append(str(base / "src" / arg))
    elif arg == "../bin/scip":
        new.append(str(binary))
    else:
        new.append(arg)
new.insert(1, str(obj))
subprocess.run(new, cwd=out, check=True)
subprocess.run([str(binary)], check=True)
