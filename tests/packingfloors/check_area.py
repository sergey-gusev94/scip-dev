"""Check every recognized area certificate in A against MINLPLib primal bounds.

Usage: check_area.py HELPER A_FILE NL_DIRECTORY INSTANCEDATA_CSV
Uses the complete affected list, without a model-name filter. Requires the public
NL corpus and its semicolon-delimited instancedata.csv. Geometry is tested with
assertions enabled in HELPER; each process has the usual solver memory/time cap.
"""
import csv
import math
import os
from pathlib import Path
import subprocess
import sys

helper, affected, nl, reference = map(Path, sys.argv[1:])
names = [name for name in affected.read_text().splitlines() if name and not name.startswith("#")]
with reference.open() as stream:
    bounds = {row["name"]: float(row["primalbound"]) for row in csv.DictReader(stream, delimiter=";")
              if row["name"] in names}
assert len(names) == len(set(names))
env = os.environ.copy()
env.update(OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1")
area_count = 0
for name in names:
    bound = bounds[name]
    assert math.isfinite(bound)
    command = [str(Path.home() / "agent-tools/solver.sh"), "80", str(helper.resolve()),
               "area", str(nl / (name + ".nl")), repr(bound)]
    result = subprocess.run(command, env=env, text=True, capture_output=True)
    print(name, result.stdout, result.stderr, flush=True)
    assert result.returncode == 0, (name, result.returncode)
    counts = [int(line.split("=")[1]) for line in result.stdout.splitlines()
              if line.startswith("area certificates=")]
    assert len(counts) == 1
    area_count += counts[0]
assert len(names) == 33 and area_count == 26, (len(names), area_count)
print(f"All {area_count} area certificates checked across all {len(names)} affected models.")
