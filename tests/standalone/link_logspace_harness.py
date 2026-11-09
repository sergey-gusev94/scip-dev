"""Link the API test using an existing static SCIP executable build.

Usage: python link_logspace_harness.py BUILD_DIRECTORY OUTPUT_EXECUTABLE
A shared-library build can link check_logspace_solution.c normally instead.
"""

import shlex
import subprocess
import sys
from pathlib import Path

build = Path(sys.argv[1]).resolve()
out = Path(sys.argv[2]).resolve()
source = Path(__file__).resolve().parents[2]
args = shlex.split((build / "src/CMakeFiles/scip.dir/link.txt").read_text())
args = [a for a in args if a != "CMakeFiles/scip.dir/main.c.o"]
args[args.index("-o") + 1] = str(out)
args[1:1] = [
    "-I" + str(source / "src"),
    "-I" + str(build),
    str(Path(__file__).with_name("check_logspace_solution.c").resolve()),
]
subprocess.run(args, cwd=build / "src", check=True)
