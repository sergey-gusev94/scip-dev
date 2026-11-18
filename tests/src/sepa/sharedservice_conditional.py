"""Conditional-only source identities and lifecycle, using native SCIP."""
import os
import unittest
from sharedservice import cip, solve

@unittest.skipUnless(os.environ.get('SCIP_TEST_BINARY'), 'set SCIP_TEST_BINARY')
class ConditionalService(unittest.TestCase):
    def test_defaults_enable_only_conditional_rows(self):
        for form in (1, 2, 3, 4):
            with self.subTest(form=form):
                output=solve(cip(form), enabled=None, conditionalonly=None)
                expected='applicable=0 acted=0' if form in (1, 2) else 'applicable=1 acted=1'
                self.assertIn('name=shared-service-conditional '+expected, output)
                self.assertNotIn('[feature] name=shared-service-perspective ', output)
        disabled=solve(cip(4), enabled=False, conditionalonly=None)
        self.assertNotIn('[feature] name=shared-service-conditional ', disabled)

    def test_source_indicator_is_required_before_substitution(self):
        for form in (1, 2):
            with self.subTest(form=form):
                self.assertIn('name=shared-service-conditional applicable=0 acted=0',
                              solve(cip(form), conditionalonly=True))
        mixed=cip(4).replace('<s>*<y0>', '<s>').replace('<s>*<y1>', '<s>')
        self.assertIn('name=shared-service-conditional applicable=0 acted=0',
                      solve(mixed, conditionalonly=True))
        for form in (3, 4):
            with self.subTest(form=form):
                self.assertIn('name=shared-service-conditional applicable=1 acted=1',
                              solve(cip(form), conditionalonly=True))

    def test_implied_continuous_selectors_refuse(self):
        text=cip(4).replace('[binary] <y', '[implicit] <y')
        self.assertIn('name=shared-service-conditional applicable=0 acted=0',
                      solve(text, conditionalonly=True))

    def test_complete_scaled_row_and_extra_incidence(self):
        text=cip(4, scale=.5, reverse=True)
        self.assertIn('name=shared-service-conditional applicable=1 acted=1',
                      solve(text, conditionalonly=True))
        text=cip(4).replace(' - 1*<s>*<y0>', ' - 1*<s>*<y0> + <other>')
        self.assertIn('name=shared-service-conditional applicable=0 acted=0',
                      solve(text, conditionalonly=True))

    def test_new_problem_clears_cached_rows(self):
        text=solve(cip(4), conditionalonly=True, repeat=True)
        self.assertEqual(text.count('name=shared-service-conditional applicable=1 acted=1'), 2)

if __name__ == '__main__':unittest.main()
