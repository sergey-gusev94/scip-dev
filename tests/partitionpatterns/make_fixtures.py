"""Regenerate the small original-model integration fixtures."""

from pathlib import Path
from itertools import combinations

F = Path(__file__).parent


def write(name, variables, rows, sense="minimize"):
    (F / (name + ".cip")).write_text(
        "STATISTICS\n  Problem name : "
        + name
        + "\nOBJECTIVE\n  Sense : "
        + sense
        + "\nVARIABLES\n"
        + "\n".join(variables)
        + "\nCONSTRAINTS\n"
        + "\n".join(rows)
        + "\nEND\n"
    )


def var(name, obj=0, free=False):
    return f"  [{'continuous' if free else 'binary'}] <{name}>: obj={obj}, original bounds=[{'-inf,+inf' if free else '0,1'}]"


def linear(name, text):
    return f"  [linear] <{name}>: {text};"


tri = [
    linear("triangle" + str(i), f"<s{i}> -<s{(i + 1) % 3}> -<s{(i + 2) % 3}> <= 0")
    for i in range(3)
]
vs = [var("s" + str(i), 1) for i in range(3)]
write("missing_triangle", vs, tri[1:])
write("nonunit_triangle", vs, [tri[0].replace("<s0>", "2<s0>", 1)] + tri[1:])
write("repeated_column", vs, tri + [linear("repeat", "<s0> +<s0> +<s1> >= 1")])
write(
    "wrong_direction",
    [var("s" + str(i)) for i in range(3)] + [var("t", 1, True)],
    tri + [linear("wrong", "<t> -<s0> <= 0")],
)
write(
    "wrong_direction_max",
    [var("s" + str(i)) for i in range(3)] + [var("t", 1, True)],
    tri + [linear("wrong", "<t> >= 0")],
    sense="maximize",
)
write(
    "infinite_side",
    [var("s" + str(i)) for i in range(3)] + [var("t", 1, True)],
    tri + [linear("wrong", "<t> <= 0")],
)
write(
    "dropped_carrier",
    [var("s0", 2**40), var("s1"), var("s2"), var("t", 1, True)],
    tri + [linear("epi", f"<t> >= {2**40}")],
)
write(
    "fourt",
    [var("s" + str(i)) for i in range(3)] + [var("t", 4, True)],
    tri + [linear("epi", "<t> >= 1")],
)
write(
    "not_a_switch",
    [var("x"), var("z"), var("y", -1)],
    [linear("link", "<x> +<z> == 1"), linear("private", "<y> +<x> <= 1")],
)
write(
    "switched_block",
    [var("x"), var("z"), var("y", -1)],
    [
        linear("link", "<x> +<z> == 1"),
        linear("switch", "<y> -<x> <= 0"),
        linear("cap", "10<y> -9<x> <= 5"),
    ],
)
edges = list(combinations(range(5), 2))
index = {e: i for i, e in enumerate(edges)}
rows = []
for a, b, c in combinations(range(5), 3):
    triple = [index[a, b], index[a, c], index[b, c]]
    for i in triple:
        rows.append(
            linear(
                "t" + str(len(rows)),
                f"<e{i}> " + "".join(f"-<e{j}> " for j in triple if j != i) + "<= 0",
            )
        )
write("pair5", [var("e" + str(i), i + 1) for i in range(10)], rows)
write(
    "nonstar_row",
    [var("e" + str(i), i + 1) for i in range(10)],
    rows + [linear("coupling", "<e0> +<e9> <= 0")],
)
amplified = "1000000*({0}) -999999*({0})"
write(
    "ambiguous_triangle",
    vs,
    ["  [nonlinear] <raw>: " + amplified.format("<s0>-<s1>-<s2>") + " <= 0;"] + tri[1:],
)
write(
    "ambiguous_link",
    [var("x"), var("z"), var("y", -1)],
    [
        "  [nonlinear] <raw>: " + amplified.format("<x>+<z>-1") + " == 0;",
        linear("switch", "<y>-<x> <= 0"),
    ],
)
write(
    "ambiguous_switch",
    [var("x"), var("z"), var("y", -1)],
    [
        linear("link", "<x>+<z> == 1"),
        "  [nonlinear] <raw>: " + amplified.format("<y>-<x>") + " <= 0;",
    ],
)
real = [index[0, 1], index[0, 2], index[1, 2]]
fake = [index[0, 1], index[0, 2], index[0, 3]]


def orientations(inds, prefix):
    return [
        linear(
            prefix + str(i),
            f"<e{i}> " + "".join(f"-<e{j}> " for j in inds if j != i) + "<= 0",
        )
        for i in inds
    ]


counterfeit = []
for a, b, c in combinations(range(5), 3):
    triple = [index[a, b], index[a, c], index[b, c]]
    rr = orientations(triple, "cycle" + str(len(counterfeit)))
    counterfeit += rr[:2] if c < 4 else rr
for center in range(4):
    inds = [index[tuple(sorted((center, v)))] for v in range(4) if v != center]
    counterfeit += orientations(inds, "star" + str(center))
write(
    "counterfeit_triangle", [var("e" + str(i), i + 1) for i in range(10)], counterfeit
)
write(
    "extra_star_orientations",
    [var("e" + str(i), i + 1) for i in range(10)],
    rows + orientations(fake, "star")[:2],
)
# Tiny structural gate refusals corresponding to crossdock and graphpart.
write(
    "link_meets_block_twice",
    [var("x"), var("z"), var("y")],
    [linear("link", "<x> +<z> == 1"), linear("private", "<y> -<x> -<z> <= 0")],
)
write(
    "row_free_block",
    [var("x"), var("z"), var("a"), var("b"), var("t", 1, True)],
    [
        linear("link_x", "<x> +<a> == 1"),
        linear("link_z", "<z> +<b> == 1"),
        "  [nonlinear] <epi>: <x>*<z> -<t> <= 0;",
    ],
)

# Both reviewers' oversized dense-preparation models, generated rather than stored large.
for name, contradiction, count in [
    ("dense_storage", True, 5000),
    ("dense_deadline", False, 10000),
]:
    vv = [var("x" + str(i), -1 if i == 62 else 0) for i in range(63)]
    rr = [linear("link", "<x0> == 1")] + [
        linear("s" + str(i), f"<x{i}> -<x0> <= 0") for i in range(1, 63)
    ]
    rr += [
        linear(
            "r" + str(i),
            f"{i + 2}<x0> >= {i + 3}"
            if contradiction
            else f"<x61> +{i + 2}<x62> <= 1000000",
        )
        for i in range(count)
    ]
    # The test runner creates these only in its scratch directory.
    if __name__ == "__main__" and "--large" in __import__("sys").argv:
        write(name, vv, rr)
