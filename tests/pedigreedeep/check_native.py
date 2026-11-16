"""Build the native envelope test: python check_native.py SCIP_BUILD OUTPUT.

SCIP_BUILD must be the requested baseline build, without either pedigree plugin.
This harness deliberately includes the new presolver translation unit and links
the legacy source itself; a feature-head build would duplicate their symbols.
SCIP_BUILD supplies benchmark-configured objects. The source and headers under
this checkout provide the certificate under test. Run OUTPUT via solver.sh.
"""
import pathlib
import shlex
import subprocess
import sys

build = pathlib.Path(sys.argv[1]).resolve()
source = pathlib.Path(__file__).resolve().parents[2] / "src"
cmd = shlex.split((build / "src/CMakeFiles/scip.dir/link.txt").read_text())
cmd[cmd.index("CMakeFiles/scip.dir/main.c.o")] = str(pathlib.Path(__file__).with_suffix(".cpp"))
cmd[cmd.index("-o") + 1] = str(pathlib.Path(sys.argv[2]).resolve())
cmd += ["-std=c++14", "-ffp-contract=off", "-I" + str(source), "-I" + str(build),
        "-I" + str(pathlib.Path.home() / "minlp-bench-data/conda/scip-deps/include"),
        str(source / "scip/presol_pedigreelift.cpp")]
subprocess.run(cmd, cwd=build / "src", check=True)
