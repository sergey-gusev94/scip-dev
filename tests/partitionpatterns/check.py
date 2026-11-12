"""Build the focused checks from the same objects as the SCIP CLI, then run them.

Usage: python3 tests/partitionpatterns/check.py BUILD_DIR OUTPUT [--baseline]
The output is also the bounded production structural-scan helper (--scan FILE).
"""
import argparse, pathlib, shlex, subprocess
p=argparse.ArgumentParser();p.add_argument('build',type=pathlib.Path);p.add_argument('output',type=pathlib.Path);p.add_argument('--baseline',action='store_true');a=p.parse_args()
root=pathlib.Path(__file__).resolve().parents[2];build=a.build.resolve();output=a.output.resolve()
link=shlex.split((build/'src/CMakeFiles/scip.dir/link.txt').read_text())
source=root/'tests/partitionpatterns/check.cpp';obj=output.with_suffix('.o')
flags=['-std=c++17','-I'+str(root/'src'),'-I'+str(build),'-I/home/sgusev/minlp-bench-data/conda/scip-deps/include']
if not a.baseline:flags+=['-DPARTITION_CANDIDATE']
subprocess.run([link[0],*flags,'-c',str(source),'-o',str(obj)],check=True)
cmd=[];i=0
while i<len(link):
    arg=link[i]
    if arg.startswith('-Wl,--dependency-file='):i+=1;continue
    if arg.endswith('main.c.o'):arg=str(obj)
    if arg=='-o':cmd.extend(['-o',str(output)]);i+=2;continue
    cmd.append(arg);i+=1
subprocess.run(cmd,cwd=build/'src',check=True)
subprocess.run([str(output),'--selftest'],check=True)
subprocess.run([str(output)],check=True)
