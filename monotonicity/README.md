# Strict Monotonicity and Sharp Bounds for the Kim-Park Ratios

Run the commands below from the root of the repository
(https://github.com/isaack31/kim-park-lean) or from the `anc` directory
of the paper's source archive.

## Theorem 1 in Lean

Use Git, Python 3.10 or later, elan, a C++17 compiler and GMP with its
C++ bindings. The project pins Lean and Mathlib to 4.24.0.

```sh
lake exe cache get
python3 monotonicity/check.py
```

This builds the counting library and the sharp upper bound by calling
`Supremum/check.py`, then verifies the growth and convergence results.
The generated files go under `tmp/sup` and `tmp/growth`. The finite checks
use large integers. To check one growth certificate at a time, append
`--jobs 1`. Use `--reuse-supremum` only if `python3 Supremum/check.py`
has already succeeded with the same sources, dependencies and toolchain.
For a nonstandard GMP installation, set `CXXFLAGS` and `LDFLAGS` to the
appropriate include and library search paths.

The two statements in `monotonicity/GrowthComplete.lean` are
`KimPark.Increment.finite_theorem` and `KimPark.Increment.unrestricted_theorem`.
They include equality at orders 1 and 2, strict increase from order 2,
both increment inequalities, the radius and sum of the forest series,
the limiting ratio and the two strict error bounds. The finite limit
lies below the unrestricted one. The unrestricted limit is the supremum
over the finite models and has the stated decimal enclosure.

* `Growth.lean` gives the separate increment and strict monotonicity
  statements for the original quotient counts. The unrestricted counts
  are the stabilized diagonal of those counts.
* `GrowthFinite.lean` covers 2 through 2300 inclusive. The C++ program
  supplies candidate coefficients. The Lean kernel checks the packed
  recurrences and the comparisons. `KPGrowthWide.lean` proves that
  multiplication with 9660-bit blocks recovers ordinary convolution
  under the verified 4800-bit digit bounds. The `Tree*.lean` files
  justify splitting the rows in halves for evaluation. `GrowthBridge.lean`
  proves that the decoded coefficients are the required counts. Fifteen
  individual palettes and one mixed comparison give 36,784 pairs of
  strict inequalities. The last comparison uses the coefficients up to
  index 2300 and thus involves the ratio at order 2301.
* `GrowthTail.lean` proves the bounds from 2300 onwards. The endpoint
  certificates construct the counting series. `GrowthCut.lean` and
  `GrowthTrace.lean` relate the two jumps on the same branch to the
  ratios. `GrowthBase.lean`, `GrowthBeta.lean` and `GrowthAverage.lean`
  bound the mass, truncated moments and integrals. `GrowthDet.lean`
  and `Increment.lean` control the determinant and the errors.
* `GrowthApproach.lean` identifies the finite limit and the true radius
  of convergence. `GrowthLimit.lean` bounds the remaining gap by
  telescoping and identifies the supremum of the unrestricted ratios.

The final audit fails if any of the checked theorems uses an axiom
outside `propext`, `Classical.choice` and `Quot.sound`. The C++ and
Python programs propose integers and generate Lean source. Their
arithmetic is outside the trusted base.

## Independent arithmetic checks for the paper

Run `python3 monotonicity/check_constants.py` for the parameters of the
critical point, the table in Corollary 2 and the numerical inequalities
used to bound the jumps, moments and errors. The helper modules in the
parent directory use only the Python standard library.

For the exact comparisons in Section 8, run

```sh
c++ -O3 -std=c++17 monotonicity/check_increments.cpp -lgmpxx -lgmp -o check_increments
./check_increments
```

With a nonstandard GMP installation, add the include and library paths
using `-I` and `-L`. The program checks divisibility before every integer
division in the recurrences. It clears positive denominators to test both
strict inequalities for each order from 2 through 2200.

Expect sixteen success lines. The first uses counts for 18 colours and
unrestricted counts together to cover every palette of size at least 18.
The other fifteen are for individual palette sizes from 3 through 17.
Together these are 35,184 pairs of inequalities. Section 7 covers all
orders from 2200 onwards. The Lean proof uses a separate cutoff of 2300
because it estimates the truncated moments directly. In both proofs the
finite and analytic ranges overlap at the cutoff.
