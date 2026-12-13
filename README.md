# The Kim–Park inequalities for locally coloured rooted forests

[Read the paper (PDF)](output/pdf/kim-park.pdf) · [Lean theorems](Conjectures/KPComplete.lean#L103) · [Version 1.0.1](https://github.com/isaack31/kim-park-lean/releases/tag/v1.0.1)

We prove [Conjecture 4.2 of Eunmi Kim and Seonjeong Park](https://arxiv.org/pdf/2612.15972v1#page=16) and determine the optimal lower constant. This repository contains the paper, its source, a Lean 4 formalization and an independent arithmetic check.

## Supplement on the optimal upper constant

[Read the supplementary proof (PDF)](output/pdf/supremum.pdf) · [Source](paper/supremum.tex) · [Exact arithmetic checks](verify_supremum.py)

The supplement argues that the limiting constant identified by Kim and Park is the least uniform upper bound. Every ratio is strictly below it, and the constant lies between 2.3218642644 and 2.3218642648. The argument uses analytic continuation, a contour estimate and exact coefficient comparisons through tree order 1451.

### Lean status on main

The [unconditional Lean theorem](Conjectures/KPCriticalLower.lean) now gives

$$
2.3218642644 < \sup_{m\ge3,\ n\ge1} \rho_m(n) \le 2.834.
$$

Lean proves that the [unrestricted forest series](Conjectures/KPTrueRadius.lean) has a positive convergence threshold $\rho$, with value $e^\xi$ there. It certifies $2.3218642644 < 1/(\rho e^\xi) < 2.3218642648$ and proves that every uniform upper bound is at least this constant. The [finite proof](Supremum/Finite.lean) covers every palette with at least three colours and every tree order from 1 to 1451. Each of these ratios is strictly below 2.321.

The **exact supremum remains conditional in Lean**. [`sharp_of_finite_tests`](Supremum/Conclusion.lean) proves that the candidate is the least upper bound and that every ratio is strictly smaller, given [inequalities at explicit endpoints](Conjectures/KPFiniteTests.lean) for each finite palette. Lean constructs the positive weights, proves the existence of the critical point from four signs and extends the moment estimates throughout the rectangle. It also checks convergence, analytic continuation, estimates on the cut and coefficient transfer. [The proof guide](Supremum/Continuation.md) explains these steps.

The [written proof of the remaining inequalities](Supremum/Corners.md) uses [exact rational arithmetic](verify_corners.py) for palettes 3 through 11 and a common bound for all palettes of size at least 12. The comparison of the infinite series with these rational bounds, including the uniform argument for large palettes, is outside Lean. The supplementary proof has not received independent human peer review.

Run `sh verify.sh` for the library and axiom audit, `python3 verify_corners.py` for the two-radius comparisons and `python3 Supremum/check.py` for the full finite certificates and combined Lean theorem. The latter generates witnesses under `tmp/sup` and takes several minutes. `python3 verify_supremum.py` checks the original supplement's arithmetic separately.

## Main result of v1.0.1

At each vertex of an unlabelled rooted forest, a single permutation can recolour all edges from that vertex to its children. Each vertex can use a different permutation. For a palette of $m$ colours, let $t_n^{(m)}$ and $f_n^{(m)}$ count trees and forests on $n$ vertices up to rooted isomorphism and these local recolourings. Include the empty forest.

Write $\rho_m(n)=t_n^{(m)}/f_{n-1}^{(m)}$. The conjecture asks for $\rho_m(n)<3$ from $n=1$ and $\rho_m(n)>2$ from $n=12$, for all $m\ge 3$. We obtain

$$
\min_{m\ge 3,\ n\ge 12}\rho_m(n)=\frac{123998}{61403}.
$$

**Only three colours and twelve vertices attain the minimum.** Every other pair in this range satisfies $\rho_m(n)>101/50$. We also prove $\rho_m(n)<1417/500$ for every $m\ge 3$ and $n\ge 1$. We do not claim that the upper bound is sharp.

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
git clone --branch v1.0.1 --depth 1 https://github.com/isaack31/kim-park-lean.git
cd kim-park-lean
lake exe cache get
./verify.sh
```

The [verification script](verify.sh) builds the project and runs [the axiom audit](Audit.lean). It fails if the audited declarations depend on axioms outside `propext`, `Classical.choice` and `Quot.sound`. The script also runs a [standard-library Python check](verify_trees.py), which can be run separately with `python3 verify_trees.py`. It uses two recurrences to compare 720 coefficients, checks the 450 input values supplied to Lean and reports the numerical minima of the three margins in Table 1.

## Paper and citation

The [English manuscript](paper/kim-park.tex) includes the vector figure [marking.pdf](paper/marking.pdf). To typeset it with Tectonic, run the following from the repository root.

```sh
tectonic -o output/pdf paper/kim-park.tex
```

The optional [figure generator](paper/figure.py) uses ReportLab. The figure is already included. The Lean proof and arithmetic check have no typesetting dependencies.

**Original problem.** Eunmi Kim and Seonjeong Park, [*Inequalities and asymptotics for locally colored rooted forests and forest-type Fano generalized Bott manifolds*](https://arxiv.org/abs/2612.15972v1), arXiv:2612.15972v1, submitted 10 December 2026, Conjecture 4.2, p. 16.

**This work.** Emile Bunel Horriere, *The Kim–Park inequalities for locally coloured rooted forests*, [v1.0.1](https://github.com/isaack31/kim-park-lean/releases/tag/v1.0.1), 13 December 2026.

**Provenance and review.** The repository owner directed OpenAI Codex agents in developing the proof, Lean code and manuscript. A separate agent reviewed the argument and reproduced the finite calculation. This preprint has not undergone independent human peer review. No claim of priority is made.
