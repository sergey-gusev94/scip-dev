"""Build tests from a shared baseline build, reusing its CMake link recipe.

Usage: python3 tests/packingfloors/compile_checks.py BASELINE_BUILD OUTPUT
No source or library copies are made. Assertions stay enabled.
"""
import pathlib
import shlex
import subprocess
import sys

build = pathlib.Path(sys.argv[1]).resolve()
output = pathlib.Path(sys.argv[2]).resolve()
source = pathlib.Path(__file__).resolve().parents[2]
args = shlex.split((build/'src/CMakeFiles/scip.dir/link.txt').read_text())
obj = str(output)+'.o'
subprocess.run([args[0], '-std=c++14', '-O2', '-UNDEBUG', '-DPACKINGFLOORS_TEST',
                '-I', str(source/'src'), '-I', str(build), '-c',
                str(source/'tests/packingfloors/check.cpp'), '-o', obj], check=True)
i=args.index('-o')
args[i+1]=str(output)
args=[a for a in args if a != 'CMakeFiles/scip.dir/main.c.o'
      and not a.endswith('/event_packingfloors.cpp.o')
      and not a.startswith('-Wl,--dependency-file=')]
args.insert(1,obj)
subprocess.run(args,cwd=build/'src',check=True)
