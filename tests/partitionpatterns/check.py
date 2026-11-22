"""Build and run certificate, solver-integration and presolver-order regressions.

Usage: python3 tests/partitionpatterns/check.py BUILD_DIR OUTPUT [--baseline]
The output is also the bounded production structural-scan helper (--scan FILE).
Set MINLPLIB_NL_DIR to add the sonet25v6 original-model optimum regression.
"""

import argparse
import os
import pathlib
import re
import shlex
import subprocess

p = argparse.ArgumentParser()
p.add_argument("build", type=pathlib.Path)
p.add_argument("output", type=pathlib.Path)
p.add_argument("--baseline", action="store_true")
a = p.parse_args()
root = pathlib.Path(__file__).resolve().parents[2]
build, output = a.build.resolve(), a.output.resolve()
link = shlex.split((build / "src/CMakeFiles/scip.dir/link.txt").read_text())
source, obj = root / "tests/partitionpatterns/check.cpp", output.with_suffix(".o")
flags = [
    "-std=c++17",
    "-I" + str(root / "src"),
    "-I" + str(build),
    *shlex.split(
        re.search(
            r"^CXX_INCLUDES = (.*)$",
            (build / "src/CMakeFiles/libscip.dir/flags.make").read_text(),
            re.M,
        )[1]
    ),
]
if not a.baseline:
    flags += ["-DPARTITION_CANDIDATE"]
subprocess.run([link[0], *flags, "-c", str(source), "-o", str(obj)], check=True)
cmd, i = [], 0
while i < len(link):
    arg = link[i]
    if arg.startswith("-Wl,--dependency-file="):
        i += 1
        continue
    if arg.endswith("main.c.o"):
        arg = str(obj)
    if arg == "-o":
        cmd.extend(["-o", str(output)])
        i += 2
        continue
    cmd.append(arg)
    i += 1
subprocess.run(cmd, cwd=build / "src", check=True)
wrapper = pathlib.Path.home() / "agent-tools/solver.sh"


def run(command):
    result = subprocess.run(
        [str(wrapper), "90", *map(str, command)],
        check=True,
        capture_output=True,
        text=True,
        timeout=95,
    )
    return result.stdout


if not a.baseline:
    fuzz = output.with_name(output.name + "-fuzz")
    subprocess.run(
        [link[0], *flags, str(source.parent / "fuzz.cpp"), "-O2", "-o", str(fuzz)],
        check=True,
    )
    print(run([fuzz]), end="")
print(run([output, "--selftest"]), end="")
print(run([output]), end="")
if not a.baseline:

    def orders(text):
        return [
            line
            for line in text.splitlines()
            if line.startswith(("priority ", "after-name ", "copy "))
        ]

    fixtures = [
        ("carrier", 9, True),
        ("carrier_max", 14, True),
        ("conditioned", -1, True),
        ("cubic_cost", -10, True),
        ("ambiguous", 9, False),
        ("nonrepresentable", 25 / 3, False),
    ]
    for name, optimum, finishes in fixtures:
        path = source.parent / (name + ".cip")
        expected = orders(run([output, "--order-file", path]))
        for mode in [[], ["on"], ["on", "bound"]]:
            assert orders(run([output, "--order-file", path, *mode])) == expected, (
                name,
                mode,
            )
        for bound_only in (False, True):
            commands = [
                "set limits time 60",
                "set presolving partitionpatterns enabled TRUE",
            ]
            if bound_only:
                commands += ["set presolving partitionpatterns advanced searchlimit 0"]
            commands += ["read " + str(path), "optimize", "display statistics", "quit"]
            text = run(
                [build / "bin/scip", *[arg for c in commands for arg in ["-c", c]]]
            )
            assert "[optimal solution found]" in text, (name, text[-2000:])
            value = float(re.search(r"^Primal Bound\s*:\s*(\S+)", text, re.M)[1])
            assert abs(value - optimum) < 1e-9, (name, value)
            if name == "ambiguous" or (name == "nonrepresentable" and not bound_only):
                assert "outcome=refused" in text and "acted=0" in text, name
            elif bound_only:
                assert (
                    "outcome=bound-" in text and "outcome=proof-finish" not in text
                ), name
            elif finishes:
                assert "outcome=proof-finish" in text and "acted=1" in text, name
        print("integration and order:", name)
    nlroot = os.environ.get(
        "MINLPLIB_NL_DIR", str(pathlib.Path.home() / ".cache/minlplib/minlplib/nl")
    )
    if not (pathlib.Path(nlroot) / "sonet25v6.nl").exists():
        nlroot = str(
            pathlib.Path.home() / "work/reset-20261102/discopt/bench-home/minlplib/nl"
        )
    if not (pathlib.Path(nlroot) / "sonet25v6.nl").exists():
        raise SystemExit("REQUIRED sonet25v6 fixture missing; set MINLPLIB_NL_DIR")
    if nlroot:
        text = run(
            [
                build / "bin/scip",
                "-c",
                "set limits time 60",
                "-c",
                "set presolving partitionpatterns enabled TRUE",
                "-c",
                "read " + str(pathlib.Path(nlroot) / "sonet25v6.nl"),
                "-c",
                "optimize",
                "-c",
                "quit",
            ]
        )
        assert "[optimal solution found]" in text and "outcome=proof-finish" in text
        assert float(re.search(r"^Primal Bound\s*:\s*(\S+)", text, re.M)[1]) == -30820
        print("original-model regression: sonet25v6 -30820")

if not a.baseline:
    for name in [
        "missing_triangle",
        "nonunit_triangle",
        "repeated_column",
        "wrong_direction",
        "wrong_direction_max",
        "infinite_side",
        "dropped_carrier",
        "fourt",
        "switched_block",
        "not_a_switch",
        "nonstar_row",
        "counterfeit_triangle",
        "extra_star_orientations",
        "pair5",
        "ambiguous_triangle",
        "ambiguous_link",
        "ambiguous_switch",
    ]:
        path = source.parent / (name + ".cip")

        def solve(on):
            commands = ["set limits time 20"]
            if on:
                commands += [
                    "set presolving partitionpatterns enabled TRUE",
                    "set presolving partitionpatterns advanced searchlimit 0",
                ]
            commands += ["read " + str(path), "optimize", "quit"]
            return run(
                [build / "bin/scip", *[arg for c in commands for arg in ["-c", c]]]
            )

        base, on = solve(False), solve(True)
        if name in ["wrong_direction", "wrong_direction_max", "infinite_side"]:
            assert "unbounded" in on and "outcome=refused" in on, name
        else:
            bv = float(re.search(r"^Primal Bound\s*:\s*(\S+)", base, re.M)[1])
            ov = float(re.search(r"^Primal Bound\s*:\s*(\S+)", on, re.M)[1])
            assert bv == ov, (name, bv, ov)
        if name in [
            "missing_triangle",
            "nonunit_triangle",
            "repeated_column",
            "dropped_carrier",
            "nonstar_row",
            "counterfeit_triangle",
            "ambiguous_triangle",
            "ambiguous_link",
            "ambiguous_switch",
        ]:
            assert "outcome=refused" in on, name
        if name == "fourt":
            safe = float(re.search(r"safe=(\S+)", on)[1])
            assert safe <= 4 * (1 - 1e-6), safe
        if name in [
            "pair5",
            "switched_block",
            "not_a_switch",
            "extra_star_orientations",
        ]:
            commands = [
                "set limits time 20",
                "set presolving partitionpatterns enabled TRUE",
                "read " + str(path),
                "optimize",
                "quit",
            ]
            finished = run(
                [build / "bin/scip", *[arg for c in commands for arg in ["-c", c]]]
            )
            assert "outcome=proof-finish" in finished, name
        print("safety fixture:", name)
    for contradiction in [False, True]:
        path = output.with_name("dense-" + str(contradiction) + ".cip")
        lines = [
            "STATISTICS",
            " Problem name : dense",
            "OBJECTIVE",
            " Sense : minimize",
            "VARIABLES",
        ]
        lines += [
            f" [binary] <x{i}>: obj={-1 if i == 62 else 0}, original bounds=[0,1]"
            for i in range(63)
        ]
        if contradiction:
            lines = [
                line.replace("obj=-1", "obj=1").replace("obj=0", "obj=1")
                for line in lines
            ]
            lines += [" [binary] <y>: obj=1, original bounds=[0,1]"]
        lines += [
            "CONSTRAINTS",
            " [linear] <link>: "
            + ("<x0> +<y> == 1;" if contradiction else "<x0> == 1;"),
        ]
        lines += [f" [linear] <s{i}>: <x{i}> -<x0> <= 0;" for i in range(1, 63)]
        lines += [
            f" [linear] <r{i}>: "
            + (
                f"{i + 2}<x0> >= {i + 3};"
                if contradiction
                else f"<x61> +{i + 2}<x62> <= 1000000;"
            )
            for i in range(5000 if contradiction else 10000)
        ]
        path.write_text("\n".join(lines) + "\nEND\n")
        text = run(
            [
                build / "bin/scip",
                "-c",
                "set limits time 2",
                "-c",
                "set presolving partitionpatterns enabled TRUE",
                "-c",
                "read " + str(path),
                "-c",
                "optimize",
                "-c",
                "quit",
            ]
        )
        seconds = float(
            re.search(r"\[feature\] name=partitionpatterns .*seconds=(\S+)", text)[1]
        )
        assert seconds < 2.0 and "acted=0" in text, (contradiction, seconds)
        assert "reason=preparation storage" in text or "deadline" in text, (
            contradiction,
            text[-2000:],
        )
        path.unlink()
        print("dense preparation bounded:", contradiction, seconds)

if not a.baseline:
    for name in ["link_meets_block_twice", "row_free_block"]:
        text = run([output, "--scan", source.parent / (name + ".cip")])
        assert "applicable=0" in text, (name, text)
        print("structural gate refusal:", name)

if not a.baseline:
    print(run([output, "--source-safety", source.parent / "carrier.cip"]), end="")
    for mode in ["dual", "changed", "invalid"]:
        print(
            run([output, "--exec-safety", source.parent / "carrier.cip", mode]), end=""
        )
    for mode in ["incumbent", "optimal-incumbent", "paid-incumbent"]:
        print(run([output, "--exec-safety", source.parent / "pair5.cip", mode]), end="")
        print("publication guard:", mode)

if not a.baseline:
    print(run([output, "--fixed-safety", source.parent / "conditioned.cip"]), end="")

if not a.baseline:
    print(run([output, "--audit-floor", source.parent / "carrier.cip"]), end="")
    print(run([output, "--audit-floor", source.parent / "carrier.cip", "before-publication"]), end="")
