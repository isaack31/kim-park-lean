# The Kim–Park inequalities for locally coloured rooted forests

[Read the paper (PDF)](output/pdf/kim-park.pdf) · [Lean theorems](Conjectures/KPComplete.lean#L103) · [Version 1.0.1](https://github.com/isaack31/kim-park-lean/releases/tag/v1.0.1)

We prove [Conjecture 4.2 of Eunmi Kim and Seonjeong Park](https://arxiv.org/pdf/2612.15972v1#page=16) and determine the optimal lower constant. This repository contains the paper, its source, a Lean 4 formalization and an independent arithmetic check.

## Supplement on the optimal upper constant

[Read the supplementary proof (PDF)](output/pdf/supremum.pdf) · [Source](paper/supremum.tex) · [Exact arithmetic checks](verify_supremum.py)

The supplement argues that the limiting constant identified by Kim and Park is the least uniform upper bound. Every ratio is strictly below it, and the constant lies between 2.3218642644 and 2.3218642648. The argument uses analytic continuation, a contour estimate and exact coefficient comparisons through tree order 1451.

Run `python3 verify_supremum.py` from this directory. This checks the numerical bounds and finite cases. The analytic argument is a research draft, outside the Lean formalization in v1.0.1. It has not been independently peer reviewed.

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
