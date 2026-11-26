"""Build and run the published-bound checks against an existing SCIP CMake build.

Usage: python3 tests/publishedbound/run.py BUILD OUTPUT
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
subprocess.run([link[0], *flags, '-c', str(root/'tests/publishedbound/check.cpp'), '-o', str(output/'check.o')], check=True)
link = [str(output/'check.o') if x == 'CMakeFiles/scip.dir/main.c.o' else x for x in link]
link[link.index('-o')+1] = str(output/'publishedbound-check')
subprocess.run(link, cwd=build/'src', check=True)
subprocess.run([str(Path.home()/'agent-tools/solver.sh'), '60', str(output/'publishedbound-check')], check=True)
