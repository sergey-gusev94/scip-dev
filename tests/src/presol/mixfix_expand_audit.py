"""Expand exact-number references in a SCIP mixfix log for independent auditing.

Usage: python3 mixfix_expand_audit.py solver.log > expanded.log
Names and ordinary solver output are preserved verbatim.
"""
import re
import sys

PREFIXES = ("component h=", "record=", "group source=", "sink=", "delivery=", "g=",
            "inventory row=", "inventory term=", "box column=", "premise row=",
            "gate column=", "packing row=")


def expand(lines):
    values = {}
    for line in lines:
        if line.strip() == "mixfix exact certificate":
            values.clear()
        elif line.startswith("rational id="):
            match = re.fullmatch(r"rational id=(\d+) value=(-?\d+(?:/[1-9]\d*)?)\s*", line)
            if match is None:
                raise ValueError("invalid exact-number definition")
            index, value = match.groups()
            if int(index) != len(values):
                raise ValueError("duplicate or nonconsecutive exact-number definition")
            values[index] = value
            continue
        elif line.startswith(PREFIXES):
            def literal(match):
                if match[1] not in values:
                    raise ValueError("undefined exact-number reference")
                return values[match[1]]
            line = re.sub(r"@(\d+)", literal, line)
        yield line


if __name__ == "__main__":
    with open(sys.argv[1]) as source:
        sys.stdout.writelines(expand(source))
