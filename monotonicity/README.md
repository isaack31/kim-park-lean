# Strict Monotonicity and Sharp Bounds for the Kim-Park Ratios

Run the commands below from the root of the repository
(https://github.com/isaack31/kim-park-lean) or from the `anc` directory
of the paper's source archive.

## Theorem 1, optimal increments and convergence bounds in Lean

Use Git, Python 3.10 or later and elan. The project pins Lean and Mathlib
to 4.24.0. Only the independent arithmetic check below needs C++ and GMP.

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

The two statements in `monotonicity/GrowthComplete.lean` are
`KimPark.Increment.finite_theorem` and `KimPark.Increment.unrestricted_theorem`.
They include equality at orders 1 and 2, strict increase from order 2,
both increment inequalities, the radius and sum of the forest series,
the limiting ratio and the two strict error bounds. The finite limit
lies below the unrestricted one. The unrestricted limit is the supremum
over the finite models and has the stated decimal enclosure.

The stronger theorem `KimPark.Increment.sharp_growth` in `Growth.lean`
gives the exact minimum 25/42 and maximum 480/133 of the increment
multiplied by the square of the order. The only equality cases are
(4, 5) and (4, 6), respectively, with the palette size listed first.
`unrestricted_sharp_growth` proves both inequalities strictly on the
stabilized diagonal. The paper's original increment bounds follow
immediately. See the [proof of the stronger theorem](https://github.com/isaack31/kim-park-lean/blob/main/monotonicity/SharpIncrements.md).

Two further theorems in `GrowthComplete.lean` bound the distance to the limit.
For every order $n\ge 2$, `KimPark.Increment.finite_gap` and
`KimPark.Increment.unrestricted_gap` give
$25/(42n)<C_m-q_m(n)<480/(133(n-1/2))$. The finite theorem identifies
the radius and sum defining $C_m$. The unrestricted theorem uses
$C_\infty=\sup_{m\ge3,\,j\ge1}q_m(j)$. Both use the same comparison of
reciprocals, `gap_of_tendsto` in `GrowthLimit.lean`.

* `Growth.lean` states the bounds and strict monotonicity in terms of
  the original quotient counts.
* `GrowthFinite.lean` covers 2 through 2200 inclusive. Fifteen individual
  palettes and one mixed comparison give 35,184 pairs of inequalities.
  The last comparison uses coefficients through index 2200 and the ratio
  at order 2201. The elaborator `kpRow!` supplies the coefficients. The
  kernel checks their defining equations, including all exact divisions.
* The same three files handle all certificate ranges. `Conjectures/KPFinite.lean`
  sets the block sizes, `Conjectures/KPDecode.lean` rules out carries and
  `Conjectures/KPRecurrences.lean` proves uniqueness. For growth the
  coefficients have at most 4544 bits and the blocks have 9152 bits.
  `Tree*.lean` justifies evaluating the sums by splitting the rows in
  halves. `GrowthBridge.lean` transfers the comparisons to the quotients
  and evaluates the two exceptional increments exactly.
* `GrowthBand.lean` and `GrowthBox.lean` use one additional sample in
  each of the nine critical point boxes. The generated module `GBands`
  checks the samples. `GrowthLip.lean` bounds the two jumps on the cut.
* `GrowthBase.lean` and `GrowthBeta.lean` bound the mass and the first
  two moments of the weight. `GrowthDet.lean` orders the moments of the
  two densities. `GrowthCovariance.lean` bounds their determinant.
* `GrowthCut.lean` and `GrowthTrace.lean` bound the contour errors.
  `GrowthTransfer.lean` transfers the determinant estimate to consecutive
  ratios. `GrowthTail.lean` applies this single argument to prove the
  optimal increment bounds, a coefficient lower bound and convergence
  from order 2200 onwards. `Increment.lean` also proves the general
  probability estimates used in the paper.
* `GrowthApproach.lean` identifies the finite limit and the true radius
  of convergence. `GrowthLimit.lean` bounds the remaining gap by
  telescoping and identifies the supremum of the unrestricted ratios.

The final audit in `GrowthComplete.lean` checks all 19 theorems and fails
if any of them depends on an axiom outside `propext`, `Classical.choice`
and `Quot.sound`. The kernel checks the proofs independently of the Python
generators and the C++ program.

## Independent arithmetic checks for the paper

Run `python3 monotonicity/check_constants.py` for the parameters of the
critical point, the table in Corollary 2 and the numerical inequalities
used to bound the jumps, moments and errors. The helper modules in the
parent directory use only the Python standard library.

For the exact comparisons in Section 8, use a C++17 compiler and GMP with
its C++ bindings. Run

```sh
c++ -O3 -std=c++17 monotonicity/check_increments.cpp -lgmpxx -lgmp -o check_increments
./check_increments
```

With a nonstandard GMP installation, add the include and library paths
using `-I` and `-L`. The program checks divisibility before every integer
division in the recurrences. It clears positive denominators to test the
optimal bounds for each order from 2 through 2200. It requires equality
at the specified endpoint in each exceptional case and strict inequalities
everywhere else.

Expect sixteen success lines. The first uses counts for 18 colours and
unrestricted counts together to cover every palette of size at least 18.
The other fifteen are for individual palette sizes from 3 through 17.
Together these are 35,184 pairs of inequalities. Section 7 covers all
orders from 2200 onwards. The two ranges overlap at the cutoff in both
the manuscript and the formal proof.
