"""Build/run the standalone tests against an existing SCIP CMake build.

Usage: python3 tests/neighborhoodtours/run.py BUILD OUTPUT [BOOST_INCLUDE]
The build may be the pinned baseline: native.cpp includes the complete adapter.
"""
from pathlib import Path
import shlex
import subprocess
import sys

build, output = map(lambda p: Path(p).resolve(), sys.argv[1:3])
root = Path(__file__).resolve().parents[2]
output.mkdir(parents=True, exist_ok=True)
link = shlex.split((build/'src/CMakeFiles/scip.dir/link.txt').read_text())
flags = ['-std=c++17', '-O2', '-I'+str(root/'src'), '-I'+str(build)]
if len(sys.argv) > 3:
    flags.append('-I'+str(Path(sys.argv[3]).resolve()))
subprocess.run([link[0], *flags, str(root/'tests/neighborhoodtours/core.cpp'), '-o', str(output/'core-test')], check=True)
subprocess.run([link[0], *flags, '-c', str(root/'tests/neighborhoodtours/native.cpp'), '-o', str(output/'native-test.o')], check=True)
link = [str(output/'native-test.o') if x == 'CMakeFiles/scip.dir/main.c.o' else x for x in link
        if not x.endswith('/sepa_neighborhoodtours.cpp.o')]
link[link.index('-o')+1] = str(output/'native-test')
subprocess.run(link, cwd=build/'src', check=True)
for name in ('core-test', 'native-test'):
    subprocess.run([str(Path.home()/'agent-tools/solver.sh'), '60', str(output/name)], check=True)

# Main includes reflection-rescue. Exercise the cross-plugin regression on
# ordinary test runs too; the baseline has no such plugin/source.
if (root/'src/scip/presol_reflectionrescue.cpp').is_file():
    subprocess.run([str(Path.home()/'agent-tools/solver.sh'), '60',
                    str(output/'native-test'), '--reflection'], check=True)
