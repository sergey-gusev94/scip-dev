"""Native publication regressions; run with SCIP_TEST_BINARY set."""
import os
from fractions import Fraction
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

BINARY = os.environ.get('SCIP_TEST_BINARY')


def model(opening, conditional=False, mixed=False):
    law = '<s>*<t0>+<t0>-<s>*<y0>' if conditional else '<s>*<t0>+<t0>-<s>'
    law1 = '<s>*<t1>+<t1>-<s>*<y1>' if conditional else '<s>*<t1>+<t1>-<s>'
    if mixed:
        law = '<s>*<t0>+<t0>*<y0>-<s>'  # broad recognizer also matches this
    return f'''STATISTICS
  Problem name : station-contract
OBJECTIVE
  Sense : minimize
VARIABLES
  [continuous] <s>: obj=1, original bounds=[0,+inf]
  [continuous] <t0>: obj=0, original bounds=[0,1]
  [continuous] <t1>: obj=0, original bounds=[0,1]
  [binary] <y0>: obj={opening}, original bounds=[0,1]
  [binary] <y1>: obj={2*opening+1}, original bounds=[0,1]
  [binary] <z>: obj=0, original bounds=[0,1]
CONSTRAINTS
  [linear] <assign>: <z>[B] == 1;
  [linear] <pack>: <y0>[B]+<y1>[B] <= 1;
  [linear] <off0>: <t0>[C]-<y0>[B] <= 0;
  [linear] <off1>: <t1>[C]-<y1>[B] <= 0;
  [linear] <load>: <z>[B]-4<t0>[C]-8<t1>[C] == 0;
  [nonlinear] <capacity0>: {law} <= 0;
  [nonlinear] <capacity1>: {law1} <= 0;
END
'''


def run(opening=1, *, near=False, conditional=False, mixed=False, gate=False, epsilon=1e-9, text=None, existing_exact=False, warm_text=None, repeat=False, workbudget=None):
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp)/'model.cip'
        source.write_text(model(opening, conditional, mixed) if text is None else text)
        commands = ['set presolving maxrounds 0', 'set propagating maxroundsroot 0', 'set propagating maxrounds 0', 'set heuristics emphasis off', 'set limits nodes 1',
                    'set limits time 10', f'set numerics epsilon {epsilon}', f'read {source}']
        if near or existing_exact or warm_text is not None:
            sol = Path(tmp)/'near.sol'
            y = 1-2**-21 if near else 1.
            sol.write_text(warm_text if warm_text is not None else f's 0.3333333333333333\nt0 0.25\ny0 {y:.17g}\nz 1\n')
            commands.append(f'read {sol}')
        if gate:
            commands += ['set presolving sharedservicemodels enabled FALSE',
                         'set separating sharedservice enabled TRUE',
                         'set separating sharedservice conditionalonly TRUE']
        else:
            commands += ['set presolving sharedservicemodels enabled TRUE']
        if workbudget is not None:
            commands += [f"set presolving sharedservicemodels workbudget {'TRUE' if workbudget else 'FALSE'}"]
        commands += ['optimize']
        if repeat:
            second=Path(tmp)/'second.cip'
            second.write_text(source.read_text().replace('+<t0>', '+2*<t0>').replace('+<t1>', '+2*<t1>'))
            commands += [f'read {second}', 'optimize']
        commands += ['quit']
        args = [BINARY]
        for command in commands:
            args += ['-c', command]
        result = subprocess.run(args, capture_output=True, text=True, timeout=15)
        output = result.stdout+result.stderr
        if result.returncode or 'error reading' in output.lower():
            raise AssertionError(output)
        return output


@unittest.skipUnless(BINARY, 'set SCIP_TEST_BINARY')
class Publication(unittest.TestCase):
    def test_assignment_rows_cannot_contain_mode_selectors(self):
        for name in ('leak1', 'leak2'):
            with self.subTest(model=name):
                text = Path(__file__).with_name(f'sharedservicemodels_{name}.cip').read_text()
                output = run(text=text)
                self.assertIn('name=shared-service-models applicable=0 acted=0', output)
                self.assertNotIn('exact_finishes=1', output)

    def test_implicit_selectors_refuse(self):
        text = model(1, conditional=True).replace('[binary] <y', '[implicit] <y')
        text = text.replace('<y0>[B]', '<y0>[M]').replace('<y1>[B]', '<y1>[M]')
        for gate in (False, True):
            with self.subTest(gate=gate):
                output = run(text=text, gate=gate)
                name = 'shared-service-conditional' if gate else 'shared-service-models'
                self.assertIn(f'name={name} applicable=0 acted=0', output)

    def test_whole_capacity_row_including_outer_scale(self):
        text=model(1,conditional=True)
        law='<s>*<t0>+<t0>-<s>*<y0>'
        wrapped=text.replace(f'{law} <= 0;',f'-2*({law}) >= 0;')
        extra=text.replace(f'{law} <= 0;',f'{law}+<y1> <= 0;')
        for gate in (False,True):
            with self.subTest(gate=gate):
                name='shared-service-conditional' if gate else 'shared-service-models'
                self.assertIn(f'name={name} applicable=1 acted=1',run(text=wrapped,gate=gate))
                self.assertIn(f'name={name} applicable=0 acted=0',run(text=extra,gate=gate))

    def test_new_problem_has_no_cached_rows_or_witness(self):
        for gate in (False,True):
            with self.subTest(gate=gate):
                output=run(conditional=True,gate=gate,repeat=True)
                name='shared-service-conditional' if gate else 'shared-service-models'
                self.assertEqual(output.count(f'name={name} applicable=1 acted=1'),2)

    def test_exact_closure(self):
        output = run()
        self.assertIn('name=shared-service-models applicable=1 acted=1', output)
        self.assertIn('optimal solution found', output)

    def test_deadline_mode_keeps_closure_and_guards(self):
        # The other tests run with the default work budget; this one switches it off.
        output = run(workbudget=False)
        self.assertIn('name=shared-service-models applicable=1 acted=1', output)
        self.assertIn('optimal solution found', output)
        output = run(1, near=True, workbudget=False)
        self.assertIn('refusal=incumbent-guard', output)
        self.assertIn('name=shared-service-models applicable=1 acted=0', output)
        output = run(2**30, epsilon=1e-6, workbudget=False)
        self.assertIn('refusal=precision', output)

    def test_coarse_transport_leaves_no_unpaid_bound(self):
        output = run(2**30, epsilon=1e-6)
        self.assertIn('refusal=precision', output)
        self.assertIn('name=shared-service-models applicable=1 acted=0', output)

    def test_epsilon_smaller_than_cap(self):
        output = run(2**20, epsilon=1e-12)
        self.assertIn('refusal=precision', output)
        self.assertIn('name=shared-service-models applicable=1 acted=0', output)

    def test_both_substitution_counterexamples_hit_incumbent_guard(self):
        for b in (2**20, 2**30):
            with self.subTest(b=b):
                output = run(b, near=True)
                self.assertIn('refusal=incumbent-guard', output)
                self.assertIn('guard_refusals=1', output)
                self.assertIn('name=shared-service-models applicable=1 acted=0', output)

    def test_guard_uses_objective_epsilon_instead_of_feastol(self):
        output = run(1, near=True)  # incumbent saves 2^-21, between 1e-9 and 1e-6
        self.assertIn('refusal=incumbent-guard', output)
        self.assertIn('guard_refusals=1', output)
        self.assertIn('name=shared-service-models applicable=1 acted=0', output)

    def test_guard_has_no_one_ulp_allowance(self):
        text = model(2**26).replace('<s>*<t0>+<t0>-<s>', '<s>*<t0>+3*<t0>-<s>')
        text = text.replace('<s>*<t1>+<t1>-<s>', '<s>*<t1>+3*<t1>-<s>')
        # The exact optimum is 2^26+1; this accepted incumbent is one ulp
        # below it (2^-26 > 1e-9), but still within feasibility tolerance.
        warm = f's 1\nt0 0.25\ny0 {1-2**-52:.17g}\nz 1\n'
        output = run(text=text, warm_text=warm)
        self.assertIn('refusal=incumbent-guard', output)
        self.assertIn('guard_refusals=1', output)
        self.assertIn('name=shared-service-models applicable=1 acted=0', output)

    def test_large_offset_uses_native_objective_units_and_transport(self):
        for coefficient in (1, 3):
            with self.subTest(coefficient=coefficient):
                text = model(1).replace('  Sense : minimize\n', f'  Sense : minimize\n  Offset : {2**30}\n')
                for mode in (0, 1):
                    text = text.replace(f'<s>*<t{mode}>+<t{mode}>-<s>',
                                        f'<s>*<t{mode}>+{coefficient}*<t{mode}>-<s>')
                output = run(text=text)
                if coefficient == 1:
                    self.assertIn('refusal=precision', output)
                    self.assertIn('name=shared-service-models applicable=1 acted=0', output)
                else:
                    self.assertIn('name=shared-service-models applicable=1 acted=1', output)
                    self.assertIn('exact_finishes=1', output)

    def test_rejected_witness_leaves_no_unpaid_bound(self):
        output = run(existing_exact=True)
        self.assertIn('refusal=witness-rejected', output)
        self.assertIn('exact_finishes=0', output)
        self.assertIn('name=shared-service-models applicable=1 acted=0', output)

    def test_stored_witness_must_remain_the_best_solution(self):
        # The two conditional modes have the same exact optimum 4/3. A
        # different selector vector can remain best while SCIP also stores
        # our witness, even with an objective saving smaller than epsilon.
        text = model(1, conditional=True).replace('[binary] <y1>: obj=3,',
                                                  '[binary] <y1>: obj=1,')
        text = text.replace('-8<t1>', '-4<t1>')
        for saving in (0., 4e-10):
            with self.subTest(saving=saving):
                service = 1/3-saving
                gap = Fraction(4, 3)-1-Fraction(service)
                self.assertGreater(gap, 0)
                self.assertLess(gap, Fraction(1, 10**9))
                warm = f's {service:.17g}\nt1 0.25\ny1 1\nz 1\n'
                output = run(text=text, warm_text=warm)
                self.assertIn('1/1 feasible solution given by solution candidate storage', output)
                self.assertIn('refusal=witness-not-best', output)
                self.assertIn('name=shared-service-models applicable=1 acted=1', output)
                self.assertIn('guard_refusals=1 exact_finishes=0', output)
                self.assertNotIn('optimal solution found', output)

    def test_integer_recourse_is_not_an_exact_witness(self):
        # Native integrality accepts these near-integer recourse values. They
        # cannot provide the exactly feasible witness required for an unpaid bound.
        service = model(1).replace('[continuous] <s>', '[integer] <s>')
        service = service.replace('-4<t0>', '-2<t0>')
        service = service.replace('<s>*<t0>+<t0>-<s>',
                                  f'<s>*<t0>+{1-2**-21:.17g}*<t0>-<s>')
        load = model(1).replace('[continuous] <t0>: obj=0, original bounds=[0,1]',
                                '[integer] <t0>: obj=0, original bounds=[0,2]')
        load = load.replace('<t0>[C]', '<t0>[I]')
        load = load.replace('<z>[B]-4<t0>[I]-8<t1>[C]',
                            f'{2**21-1}<z>[B]-{2**21}<t0>[I]-{4*2**21}<t1>[C]')
        load = load.replace('<s>*<t0>+<t0>-<s>', '<s>*<t0>+<t0>-2*<s>')
        for text in (service, load):
            with self.subTest(text=text):
                output = run(text=text)
                self.assertIn('name=shared-service-models applicable=0 acted=0', output)

    def test_gate_requires_source_indicator_monomial(self):
        for conditional, mixed in ((False, False), (False, True)):
            with self.subTest(conditional=conditional, mixed=mixed):
                output = run(conditional=conditional, mixed=mixed, gate=True)
                self.assertIn('name=shared-service-conditional applicable=0 acted=0', output)
        output = run(conditional=True, gate=True)
        self.assertIn('name=shared-service-conditional applicable=1 acted=1', output)


if __name__ == '__main__':
    unittest.main()
