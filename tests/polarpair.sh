#!/usr/bin/env bash
# Standalone row-regression test; SCIPPREFIX is a shared build's build directory.
set -euo pipefail
prefix=$1
scratch=$2
mkdir -p "$scratch"
cc -std=c99 -O1 -I src -I "$prefix" tests/polarpair.c -L "$prefix/lib" \
  -Wl,-rpath,"$prefix/lib" -lscip -lm -o "$scratch/polarpair-test"
(ulimit -v 5242880; OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 timeout 30 "$scratch/polarpair-test")
rm "$scratch/polarpair-test"
