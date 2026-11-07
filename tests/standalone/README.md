The focused log-space tests use pytest and PySCIPOpt to create source fixtures.
SCIP_BIN must point to a feature executable; all subprocesses use solver.sh.
Set SCIP_LOGSPACE_HARNESS to the API test executable to exercise transformed
candidates with omitted log columns and source-accepted tolerance violations.

Build check_logspace_solution.c with the same SCIP objects/libraries as the
executable, replacing main.c.o with this test file, or link it against a shared
SCIP feature library. For the static CMake executable build, run
`python tests/standalone/link_logspace_harness.py BUILD_DIRECTORY OUTPUT_EXECUTABLE`.
Then run:

    SCIP_BIN=/path/to/scip SCIP_LOGSPACE_HARNESS=/path/to/check_logspace_solution \
        python -m pytest tests/standalone/test_logspace.py -q

The API test disables other presolver plugins and uses one presolve round. It
checks original-space acceptance before augmentation, then checks the same
physical candidate in transformed space without supplying new columns. It also
frees the transformed problem and verifies that a new transformation adds one
fresh block. The CLI tests check original objective values, private-code tables,
nonpositive-code refusal and switch-off inactivity.
An API fixture retains three copies of one column in a linear row and checks
that the feature refuses it before adding anything.
