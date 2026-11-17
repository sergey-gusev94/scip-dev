"""Build the native test: python check_native.py SCIP_BUILD OUTPUT [HEADERS].

SCIP_BUILD must be the requested baseline build, without either pedigree plugin.
This harness deliberately includes the new presolver translation unit and links
the legacy source itself; a feature-head build would duplicate their symbols.
SCIP_BUILD supplies benchmark-configured objects. The source and headers under
this checkout provide the certificate under test. HEADERS, when supplied, is
the public SCIP header root matching SCIP_BUILD's ABI; it precedes this
checkout's headers. Current main changed SCIP_Set, so its headers cannot be
mixed with baseline objects. Run OUTPUT via solver.sh.
"""
import pathlib
import shlex
import subprocess
import sys

build = pathlib.Path(sys.argv[1]).resolve()
source = pathlib.Path(__file__).resolve().parents[2] / "src"
headers = pathlib.Path(sys.argv[3]).resolve() if len(sys.argv) > 3 else source
cmd = shlex.split((build / "src/CMakeFiles/scip.dir/link.txt").read_text())
cmd[cmd.index("CMakeFiles/scip.dir/main.c.o")] = str(pathlib.Path(__file__).with_suffix(".cpp"))
cmd[cmd.index("-o") + 1] = str(pathlib.Path(sys.argv[2]).resolve())
cmd += ["-std=c++14", "-ffp-contract=off", "-I" + str(headers), "-I" + str(source), "-I" + str(build),
        "-I" + str(pathlib.Path.home() / "minlp-bench-data/conda/scip-deps/include"),
        str(source / "scip/presol_pedigreelift.cpp")]
# Public solver headers may come from another ABI-matching checkout, but every
# certificate header and the included presolver must remain the code under test.
for name in ("pedigreelift.hpp", "pedigreedeep.hpp", "pedigreedeep_native.hpp"):
    cmd += ["-include", str(source / "scip" / name)]
subprocess.run(cmd, cwd=build / "src", check=True)
