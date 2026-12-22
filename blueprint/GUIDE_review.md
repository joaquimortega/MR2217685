# Guide for independent referees
You did not write what you review. Find problems before the statements are frozen. For every declaration check: (1) truth as written in Lean
(junk values: log 0, x/0, non-integrable Bochner integrals, ∞ - ∞, rpow, `ENNReal.ofReal` of negatives, null sets, empty sets, `n = 0`, `T` without zeros, `M < m`);
try to build counterexamples; (2) faithfulness to the printed paper; (3) no missing hypotheses, and no order-of-quantifier problem for the constants;
(4) completeness of the written proof for a literal implementer, library names exist; (5) interfaces between modules agree;
(6) NOTEBOOK candidates against the PDF. Write `reviews/rvN_….md`: verdict per module; numbered findings (declaration, blocker/major/minor, reason,
exact proposed fix). Touch nothing else. Check Lean with `scripts/lcheckfile <file>` only (one process at a time, seconds). Final message: verdicts, blockers and majors, one line each.
