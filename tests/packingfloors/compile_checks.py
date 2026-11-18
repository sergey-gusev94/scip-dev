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
production_link = args.copy()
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

# This probe uses the real registered owner, so replacing that one object with
# main's object also tests the old EVENTEXEC path. No test-only Data fields.
retained = str(output)+'-retained-event'
obj = retained+'.o'
subprocess.run([production_link[0], '-std=c++14', '-O2', '-UNDEBUG',
                '-I', str(source/'src'), '-I', str(build), '-c',
                str(source/'tests/packingfloors/retained_event.cpp'), '-o', obj], check=True)
production_link[production_link.index('-o')+1] = retained
production_link = [obj if a == 'CMakeFiles/scip.dir/main.c.o' else a
                   for a in production_link if not a.startswith('-Wl,--dependency-file=')]
subprocess.run(production_link,cwd=build/'src',check=True)
