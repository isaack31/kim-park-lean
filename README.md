# The Kim–Park inequalities for locally coloured rooted forests

[Strict Monotonicity and Sharp Bounds for the Kim-Park Ratios (PDF)](output/pdf/kim-park-ratios.pdf) · [LaTeX source](paper/kim-park-ratios.tex) · [Reproduce the checks](monotonicity/README.md)

We prove [Conjecture 4.2 of Eunmi Kim and Seonjeong Park](https://arxiv.org/pdf/2612.15972v1#page=16) and determine both optimal constants. The [original paper](output/pdf/kim-park.pdf) and [version 1.0.1](https://github.com/isaack31/kim-park-lean/releases/tag/v1.0.1) give the first set of bounds.

## Optimal bounds on consecutive increments

Write $q_m(n)=t_n^{(m)}/f_{n-1}^{(m)}$ for the tree count divided by the forest count one order below. For every palette of at least three colours, including the unrestricted model, $q_m(1)=q_m(2)=1$ and

$$
\frac{25}{42} \le n^2\bigl(q_m(n+1)-q_m(n)\bigr) \le \frac{480}{133} \qquad (n\ge 2).
$$

**The minimum occurs only at $(m,n)=(4,5)$ and the maximum only at $(4,6)$.** Both inequalities are strict in the unrestricted model. The [Lean theorem](monotonicity/Growth.lean#L16) and [proof of the optimal bounds](monotonicity/SharpIncrements.md) strengthen the increment estimates $1/100$ and $20$ in the PDF.

## Distance to the limit

The [Lean proof of Theorem 1](monotonicity/GrowthComplete.lean) identifies $C_m=1/(r_m F_m(r_m))$ as the limit of $q_m(n)$ and shows $C_m<C_\infty$ for every finite $m\ge 3$. The [increment bounds give a tighter estimate](monotonicity/SharpIncrements.md#distance-to-the-limit) for every such palette and the unrestricted model.

$$
\frac{25}{42n}<C_m-q_m(n)<\frac{480}{133(n-\tfrac12)}
\qquad(n\ge2).
$$

Both inequalities are strict, even when an increment attains its bound. The optimality result above concerns the increments alone.

## Verification

**Run `python3 monotonicity/check.py` to verify Theorem 1, the optimal increments and the error bounds.** Lean checks [35,184 pairs of inequalities](monotonicity/GrowthFinite.lean) through order 2200 and proves the [strict bounds](monotonicity/GrowthTransfer.lean) from 2200 onwards. The [C++ calculation](monotonicity/check_increments.cpp) provides an independent check of the same finite range. See the [reproduction instructions](monotonicity/README.md) for the dependencies and the axiom audit.

Run `python3 monotonicity/package.py` at the repository root to build `tmp/kim-park-arxiv.zip` with the LaTeX source, the Lean proofs and the arithmetic checks. The [article metadata](monotonicity/arxiv.txt) is separate.

## Supplement on the optimal upper constant

[Read the supplementary proof (PDF)](output/pdf/supremum.pdf) · [Source](paper/supremum.tex) · [Exact arithmetic checks](verify_supremum.py)

The limiting constant in [Kim and Park, pp. 15–16](https://arxiv.org/pdf/2612.15972v1#page=16) is the **least uniform upper bound**. No pair attains it. Write $F_\infty$ for the unrestricted forest series and $r_\infty$ for its radius of convergence. With $\rho_m(n)=t_n^{(m)}/f_{n-1}^{(m)}$,

$$
2.3218642644 <
\sup_{m\ge3,\ n\ge1}\rho_m(n)
=\frac{1}{r_\infty F_\infty(r_\infty)}
< 2.3218642648.
$$

### Lean proof on main

[The final theorems](Supremum/Sharp.lean) have no outstanding hypotheses. The formalization uses the [original quotient cardinalities](Conjectures/KPComplete.lean#L144).

| Theorem in `KimPark.Sharp` | Conclusion |
|---|---|
| `sharp` | The unrestricted radius and the sum there give the exact supremum and its decimal enclosure. |
| `optimal_constant` | Every finite-palette ratio is strictly below the supremum. Every smaller proposed bound fails for some finite pair. |
| `unrestricted_strict` | The same strict inequality holds at each order with arbitrarily many colour groups allowed. |

The [finite part](Supremum/Finite.lean) bounds every ratio through order 1451 by 2.321. For the other orders Lean checks the [contour argument](Supremum/Continuation.md) and its [endpoint inequalities](Supremum/Enclosures.md). Eight rectangles cover three through ten colours separately. A uniform estimate for differences of successive blocks covers every palette of size at least eleven.

**Run `python3 Supremum/check.py` on main for the complete theorem.** It builds the library, generates certificate modules under `tmp/sup`, checks them in Lean and audits the transitive axioms of the final results. The original, supremum and growth certificates use the same [packed recurrence proof](Conjectures/KPDecode.lean). A Lean elaborator proposes the large numerals, and the kernel checks their defining equations. The nine sets of endpoint data share one [rational certificate theorem](Supremum/BoxProof.lean). The smaller `sh verify.sh` target checks the library and the original finite window. The [alternative arithmetic argument](Supremum/Corners.md) can be checked with `python3 verify_corners.py`. The paper's separate numerical checks use `python3 verify_supremum.py`.

After the full check, [Measure.lean](Supremum/Measure.lean) counts the local theorem bodies used by `sharp` and the expression objects in them. Run it from the checkout root with the command in the file.

## Main result of v1.0.1

At each vertex of an unlabelled rooted forest, a single permutation can recolour all edges from that vertex to its children. Each vertex can use a different permutation. For a palette of $m$ colours, let $t_n^{(m)}$ and $f_n^{(m)}$ count trees and forests on $n$ vertices up to rooted isomorphism and these local recolourings. Include the empty forest.

Write $\rho_m(n)=t_n^{(m)}/f_{n-1}^{(m)}$. The conjecture asks for $\rho_m(n)<3$ from $n=1$ and $\rho_m(n)>2$ from $n=12$, for all $m\ge 3$. We obtain

$$
\min_{m\ge 3,\ n\ge 12}\rho_m(n)=\frac{123998}{61403}.
$$

**Only three colours and twelve vertices attain the minimum.** Every other pair in this range satisfies $\rho_m(n)>101/50$. We also prove $\rho_m(n)<1417/500$ for every $m\ge 3$ and $n\ge 1$. The supplement above improves this earlier upper bound.

The cutoff at twelve is necessary. For three colours the comparison changes sign in a single step.

| Tree order | Tree classes | Twice the number of forest classes one order below | Difference |
|---:|---:|---:|---:|
| 11 | 34,395 | 34,400 | −5 |
| 12 | 123,998 | 122,806 | +1,192 |

## What Lean checks

The [definitions](Conjectures/KPIsomorphism.lean) encode the local permutations. [Normalization](Conjectures/KPNormal.lean) gives a complete invariant. The [final theorems](Conjectures/KPComplete.lean) count the resulting equivalence classes directly.

| Declaration in `KimPark` | Statement |
|---|---|
| `conjecture_4_2` | Both original inequalities with their respective ranges |
| `threshold_counts` and `threshold_optimal` | Exact counts at orders 11 and 12 for three colours and failure at 11 |
| `minimum_ratio` | Sharp lower bound and both directions of the equality characterization |
| `ratio_gap` | Strict lower bound of $101/50$ away from the minimizer for $n\ge 12$ |
| `ratio_upper` | Strict upper bound of $1417/500$ for all $n\ge 1$ |

The proof adapts the construction of [Kim and Park, Theorem 3.1](https://arxiv.org/pdf/2612.15972v1#page=7) by marking a colour group at the root. Coefficient estimates give the conjectured lower bound for orders at least 65 and the stronger separation for orders at least 91. For the remaining orders, [three finite palettes and one unrestricted model](Conjectures/KPCompare.lean) suffice. The kernel checks the [integer certificate](Conjectures/KPFinite.lean) and [its decoding](Conjectures/KPDecode.lean). The proof uses generating functions and a finite calculation. The separate suggestion to find direct injections for both inequalities is not addressed here.

## Reproduce the verification

Use [elan](https://github.com/leanprover/elan), Git and Python 3.10 or later. Lean and Mathlib are pinned to 4.24.0. The first run downloads dependencies. The Mathlib cache step avoids rebuilding the library from source.

```sh
git clone --branch main --depth 1 https://github.com/isaack31/kim-park-lean.git
cd kim-park-lean
lake exe cache get
./verify.sh
python3 Supremum/check.py
```

For the original paper alone, use the [v1.0.1 tag](https://github.com/isaack31/kim-park-lean/tree/v1.0.1) and omit the final command.

The [verification script](verify.sh) builds the project and runs [the axiom audit](Audit.lean). It fails if the audited declarations depend on axioms outside `propext`, `Classical.choice` and `Quot.sound`. The script also runs a [standard-library Python check](verify_trees.py), which can be run separately with `python3 verify_trees.py`. It uses two recurrences to compare 720 coefficients and reports the numerical minima of the three margins in Table 1. The verification script adds `--lean` to compare all 450 packed input coefficients extracted from the compiled Lean definitions with the Python results.

## Paper and citation

The [English manuscript](paper/kim-park.tex) includes the vector figure [marking.pdf](paper/marking.pdf). To typeset it with Tectonic, run the following from the repository root.

```sh
tectonic -o output/pdf paper/kim-park.tex
```

The optional [figure generator](paper/figure.py) uses ReportLab. The figure is already included. The Lean proof and arithmetic check have no typesetting dependencies.

**Original problem.** Eunmi Kim and Seonjeong Park, [*Inequalities and asymptotics for locally colored rooted forests and forest-type Fano generalized Bott manifolds*](https://arxiv.org/abs/2612.15972v1), arXiv:2612.15972v1, submitted 10 December 2026, Conjecture 4.2, p. 16.

**This work.** Emile Bunel Horriere, *The Kim–Park inequalities for locally coloured rooted forests*, [v1.0.1](https://github.com/isaack31/kim-park-lean/releases/tag/v1.0.1), 13 December 2026.

**Provenance and review.** The repository owner directed OpenAI Codex agents in developing the proof, Lean code and manuscript. A separate agent reviewed the argument and reproduced the finite calculation. This preprint has not undergone independent human peer review. No claim of priority is made.
