"""Compare lifecycle orders with the same probe compiled against baseline.

Usage: python frustratedcycles_order.py BASELINE_PROBE CANDIDATE_PROBE

CTest: configure with -DFRUSTRATEDCYCLES_BASELINE_ORDER_PROBE=/abs/baseline-probe,
then run ctest --test-dir BUILD -R '^frustratedcycles' --output-on-failure.
"""
import subprocess,sys

def orders(binary,mode):
    result=subprocess.run([binary,mode],check=True,capture_output=True,text=True,timeout=60)
    return [line for line in result.stdout.splitlines() if line.startswith('ORDER ')]
expected=orders(sys.argv[1],'off')
assert len(expected)==10
for mode in ['off','on']:
    actual=orders(sys.argv[2],mode)
    assert actual==expected,(mode,expected,actual)
print('10 baseline lifecycle orders match candidate OFF and ON')
