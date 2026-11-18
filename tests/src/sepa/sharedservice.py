"""Native separator regressions. Run with SCIP_TEST_BINARY set to a built SCIP.

Uses only the standard library. Models and logs stay in a unique task scratch
folder. Each subprocess uses the campaign's solver wrapper (memory and time).
"""
import math
import os
from pathlib import Path
import re
import shlex
import subprocess
import tempfile
import unittest

BINARY=os.environ.get('SCIP_TEST_BINARY')



def cip(form=4, *, mismatch=False, packing=True, links=True, duplicate=False,
        c=1,alpha=1,scale=1,reverse=False):
    variables=['[continuous] <s>: obj=1, original bounds=[0,+inf]',
               '[binary] <y0>: obj=0, original bounds=[0,1]',
               '[binary] <y1>: obj=0, original bounds=[0,1]',
               '[binary] <other>: obj=0, original bounds=[0,1]']
    rows=[]
    for i in range(2):
        variables.append(f'[continuous] <t{i}>: obj=0, original bounds=[0,1]')
        y='y0' if duplicate else f'y{i}'
        z='other' if mismatch and i==0 else y
        if links:rows.append(f'[linear] <off{i}>: <t{i}> - <{y}> <= 0;')
        if form==1:expr=f'<t{i}> - {alpha}*<s>/({c}+<s>)'
        elif form==2:expr=f'<s>*<t{i}> + {c}*<t{i}> - {alpha}*<s>'
        elif form==3:expr=f'<s>*<t{i}> + {c}*<t{i}> - {alpha}*<s>*<{z}>'
        else:expr=f'<s>*<t{i}> + {c}*<t{i}>*<{z}> - {alpha}*<s>*<{z}>'
        expr=f'{-scale if reverse else scale}*({expr})'
        rows.append(f'[nonlinear] <cap{i}>: {expr} {">=" if reverse else "<="} 0;')
    if packing:rows.append('[linear] <packing>: <y0> + <y1> <= 1;')
    rows.append('[linear] <load>: <t0> + <t1> >= 0.53;')
    return 'STATISTICS\n Problem name: service\nOBJECTIVE\n Sense: minimize\nVARIABLES\n'+ '\n'.join(variables)+'\nCONSTRAINTS\n'+'\n'.join(rows)+'\nEND\n'


def solve(text,enabled=True,presolve=False,source=None,conditionalonly=False,repeat=False):
    with tempfile.TemporaryDirectory(prefix='sharedservice-native-') as directory:
        path=Path(source) if source else Path(directory)/'model.cip'
        if source is None:path.write_text(text)
        commands=['set limits nodes 1','set limits time 15']
        if enabled is not None:
            commands.append(f'set separating sharedservice enabled {"TRUE" if enabled else "FALSE"}')
        if conditionalonly is not None:
            commands.append(f'set separating sharedservice conditionalonly {"TRUE" if conditionalonly else "FALSE"}')
        if not presolve:commands.append('set presolving maxrounds 0')
        commands += [f'read {path}','optimize']
        if repeat:commands += [f'read {path}','optimize']
        commands += ['quit']
        cmd=shlex.split(os.environ.get('SCIP_TEST_WRAPPER',''))+[BINARY]
        for command in commands:cmd+=['-c',command]
        out=subprocess.run(cmd,capture_output=True,text=True,timeout=30,
                           env=dict(os.environ,OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1'))
        if out.returncode or 'SCIP Status' not in out.stdout:raise AssertionError(out.stdout+out.stderr)
        return out.stdout


@unittest.skipUnless(BINARY,'set SCIP_TEST_BINARY to the feature build')
class SharedService(unittest.TestCase):
    def test_encodings_scaled_reversed_and_nonunit_parameters(self):
        for form in (1,2,3,4):
            with self.subTest(form=form):
                out=solve(cip(form,c=2,alpha=3,scale=0.5,reverse=True))
                self.assertIn('applicable=1 acted=1',out)
                bound=float(re.findall(r'Dual Bound\s*:\s*([^\s]+)',out)[-1])
                self.assertLessEqual(bound,2*0.53/(3-0.53)+1e-6)
                self.assertGreater(bound,0.3)

    def test_missing_and_mismatched_premises(self):
        for kwargs in ({'packing':False},{'links':False},{'mismatch':True},{'duplicate':True}):
            with self.subTest(kwargs=kwargs):
                out=solve(cip(**kwargs))
                self.assertIn('applicable=0 acted=0',out)

    def test_packing_allows_two(self):
        out=solve(cip().replace('<y0> + <y1> <= 1','<y0> + <y1> <= 2'))
        self.assertIn('applicable=0 acted=0',out)

    def test_disabled_is_inert(self):
        self.assertNotIn('[feature] name=shared-service-perspective ',solve(cip(),enabled=False))

    def test_ordinary_presolve(self):
        out=solve(cip(),presolve=True)
        self.assertIn('optimal solution found',out)
        self.assertIn('applicable=0 acted=0',out)  # presolve eliminates/aggregates the block

    def test_real_nl_with_presolve(self):
        directory=os.environ.get('MINLPLIB_NL_DIR')
        if directory is None:self.skipTest('set MINLPLIB_NL_DIR for real-NL regression')
        path=Path(directory)/'sssd08-04persp.nl'
        if not path.exists():self.skipTest('MINLPLib cache is unavailable')
        self.assertIn('applicable=1 acted=1',solve(None,presolve=True,source=path))

    def test_cap_rows_are_safe_at_the_known_optimum(self):
        # k=128: A=16384, B=16129, cancellation at t near alpha*y.
        for k in (1,2,4,8,16,32,64,128):
            t=0.53;s=t/(1-t)
            self.assertLessEqual(k*k*t-(k-1)**2,s+1e-10)
        out=solve(cip())
        bound=float(re.findall(r'Dual Bound\s*:\s*([^\s]+)',out)[-1])
        self.assertLessEqual(bound,0.53/0.47+1e-6)
        self.assertGreaterEqual(bound,4*0.53-1-1e-6)  # the k=2 seed and packing row imply this

if __name__=='__main__':unittest.main()
