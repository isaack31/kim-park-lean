# Strict Monotonicity and Sharp Bounds for the Kim-Park Ratios

The commands below assume the current directory is `anc` in the arXiv
archive or `monotonicity` in https://github.com/isaack31/kim-park-lean.

## Rational estimates and the table of small orders

Run `python3 check_constants.py` with Python 3.10 or later. This checks
the parameters of the critical point, the table in Corollary 2 and the
numerical inequalities used to bound the jumps, moments and errors.
It imports two standard-library Python modules from this directory in
the archive, or from the repository root in a checkout. The modules also
contain separate tests for earlier papers. Only the imported functions
are needed here.

## Exact comparisons in Section 8

Use a C++17 compiler and GMP with its C++ bindings. Run

```sh
c++ -O3 -std=c++17 check_increments.cpp -lgmpxx -lgmp -o check_increments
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
orders from 2200 onwards, so the two ranges overlap.

## Lean verification

In the repository root with Lean and Mathlib 4.24.0 installed, run

```sh
lake env lean monotonicity/Increment.lean
```

The same file in the archive can be checked in a Mathlib 4.24.0 project.
The namespace `KimPark.Increment` contains the pointwise quadratic bound,
the determinant lemma and the passage from moment estimates with errors
to the increment inequalities. The analytic input estimates and the
finite computation are outside this formalization.

The separate proof of the exact supremum in the original counting model
is available at https://github.com/isaack31/kim-park-lean/tree/901a86770f1b35f75bdeef2fe0c9d6ef92eeb353 .
Run `python3 Supremum/check.py` in that repository to rebuild its
certificates and check the axioms of the final theorems.
