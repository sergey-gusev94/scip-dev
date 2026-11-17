"""Build the native readback probe: python check_rows.py BUILD OUTPUT.

BUILD is the benchmark's SCIP build directory, OUTPUT a scratch executable.
Run OUTPUT via solver.sh. Checks exported constraints and the actual first LP.
"""
import pathlib
import shlex
import subprocess
import sys

build = pathlib.Path(sys.argv[1]).resolve()
source = pathlib.Path(__file__).resolve().parents[2] / 'src'
cmd = shlex.split((build / 'src/CMakeFiles/scip.dir/link.txt').read_text())
cmd.remove('CMakeFiles/scip.dir/scip/presol_pedigreelift.cpp.o')
cmd[cmd.index('CMakeFiles/scip.dir/main.c.o')] = str(pathlib.Path(__file__).with_suffix('.cpp'))
cmd[cmd.index('-o')+1] = str(pathlib.Path(sys.argv[2]).resolve())
cmd += ['-I'+str(source), '-I'+str(build), '-I'+str(pathlib.Path.home()/'minlp-bench-data/conda/scip-deps/include')]
subprocess.run(cmd, cwd=build/'src', check=True)
