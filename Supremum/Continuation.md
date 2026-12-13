# From real generating functions to the contour estimate

The theorem [`continuation_of_real_data`](../Conjectures/KPFromReal.lean) constructs the function used by the coefficient transfer. Fix a palette size $m$, a positive radius $r$, and a real number $\eta$. Its input `RealData m r η` now follows from the endpoint estimates below. For any $0\le C\le2.33$, Lean constructs a function $G$ on the closed log-annulus

$$
0\le \operatorname{Re}w\le \log(1.018),\qquad
0\le \operatorname{Im}w\le 2\pi,\qquad z=r e^w.
$$

It proves continuity on the rectangle, holomorphy in its interior, the counting-series trace on the inner edge and the bound $|G|\le3$ on the outer edge. It identifies the difference across the cut as $2iJ(\delta)$ for $\delta=e^{\operatorname{Re}w}-1$ and proves the estimates in `Lip`. This is the domain needed for [contour deformation](../Conjectures/KPContour.lean).

## How the endpoint hypotheses are discharged

The reduction [`strict_of_finite_tests`](Conclusion.lean) uses one rectangle satisfying [`FiniteTests`](../Conjectures/KPFiniteTests.lean) for each finite palette $m\ge3$. The theorem [`all_endpoints`](Sharp.lean) constructs these rectangles. [The certificate proof](Enclosures.md) uses eight separate cases for $3\le m\le10$ and one common case for $m\ge11$. It bounds the infinite series and reduces every test to inequalities checked in Lean. The [alternative computation](Corners.md) uses a different truncation and a common box starting at $m=12$.

[A supporting line](../Conjectures/KPStationary.lean) controls the right side. [Compactness](../Conjectures/KPBoxMinimum.lean) then yields a stationary zero. [`FiniteTests.corners`](../Conjectures/KPFiniteTests.lean) starts at the largest sampled radius, constructs the rows at the stationary point and bounds them by the rows at opposite corners. It [interpolates the signed estimate](../Conjectures/KPRowOrder.lean) between $1/4$ and $1$. This gives the characteristic equations and estimates at $r$ and $1.018r$.

## From the two radii to the original series

* [Positive expansions](../Conjectures/KPPositiveSeries.lean) are closed under finite sums and products. [Cycle bounds](../Conjectures/KPPositiveCycles.lean) give positive expansions for all repeated terms. The [block recurrence](../Conjectures/KPExpansion.lean) bounds the degree in $e^a$ by $m$. Summing over the fibres of the degree map constructs the required coefficients $p_{nj}$ and all four moments. Each [restriction](../Conjectures/KPSamples.lean) multiplies the coefficients by explicit factors in $[0,1]$.
* [Interpolation](../Conjectures/KPShiftRadius.lean) bounds mass and first moment by chords in $\delta=e^x-1$ on $[0,0.018]$. Decreasing $a$ from $\eta$ multiplies each coefficient by $e^{-j(\eta-a)}$. [Moment bounds](../Conjectures/KPVerticalBounds.lean) use the single change of sign in $j^3-11j$ and $j^4-16j^2$. [An affine lower bound](../Conjectures/KPShiftLeading.lean) controls the signed first power. This proves [all the real row estimates](../Conjectures/KPFromCorners.lean). For the mixed moment the oblique inequality uses $0.2D_1$, since $0.9-11\cdot0.123/2-0.2>0$.
* For [vertex cutoffs](../Conjectures/KPSlice.lean) the dilation in a cycle of length $k$ gives a triangular summation domain. Enlarging it to a rectangle gives an upper bound. When both series converge, exhausting that domain gives equality. The [weighted Newton inequalities](../Conjectures/KPNewtonValue.lean) follow by differentiating in a separate marking variable. [The exponential formula](../Conjectures/KPMultisetValue.lean) and [the finite block identity](../Conjectures/KPBlockValue.lean) follow from the coefficient recurrences.
* [Induction on the vertex cutoff](../Conjectures/KPAtRadius.lean) bounds every partial sum of $F_m(r)$ by $e^\eta$, since deleting the root decreases the cutoff by one. The two exact multiset identities apply at the resulting point of convergence. Uniqueness of the real fixed point below $\eta$ gives $F_m(r)=e^\eta$. Thus [the circle identities](../Conjectures/KPMomentData.lean) and `RealData` follow from the moment tests.

## The unrestricted constant

The [coefficient majorant](../Conjectures/KPGrowthBound.lean) follows directly from the two multiset recurrences. Let $A_N$ and $B_N$ be the forest and group sums at $1/8$ through degree $N$. Monotonicity of the counts bounds each sum over repetitions by its length times its first term. Summing the resulting convolutions gives

$$
A_{N+1} \le 1 + A_N B_N / 8, \qquad B_{N+1} \le 1 + (A_{N+1}-1) B_N.
$$

Starting at $A_0=B_0=1$, these inequalities preserve $A_N\le5/4$ and $B_N\le3/2$. This gives the growth estimate without assuming any uniform ratio bound.

The unrestricted point and the decimal enclosure are unconditional in Lean. [The Euler recurrences](../Conjectures/KPUnlimited.lean) yield both exponential identities. At a solution of the scalar characteristic equations the cutoff argument proves convergence and the two exponential tangent inequalities force $T(\rho)=e^{-\xi}$. The strict extra factor at a larger argument gives a contradiction, establishing [the radius of convergence](../Conjectures/KPTrueRadius.lean).

To locate the parameters, the [integer checks](../Conjectures/KPEndpointDigits.lean) use the original packed coefficients. For each of the two radii and two cycle series, the kernel evaluates 56 orders and 25 repetitions ($k=2,\ldots,26$). [Geometric tails](../Conjectures/KPCycleBounds.lean) and [downward rounding](../Conjectures/KPRounding.lean) give total error at most $10^{-14}$ per sum. The [continuous scalar map](../Conjectures/KPCriticalMap.lean) crosses 1 by the [endpoint tests](../Conjectures/KPCertifiedPoint.lean). The original coefficient obstruction now gives [the lower bound on every uniform constant](../Conjectures/KPCriticalLower.lean).

## How the continuation is constructed

* [The cycle series](../Conjectures/KPHolomorphicCycles.lean) converge normally for $|z|<0.26$ by the proved $8^n$ coefficient bound. Lean obtains holomorphy of the finite cycle polynomial and of the implicit map. The [identity principle](../Conjectures/KPIdentity.lean) lifts the two real identities to the inner circle. Applying it in each variable also gives the complex expansion from the real weights. [Vertical differentiation](../Conjectures/KPVertical.lean) uses the first moment.
* [Angular estimates](../Conjectures/KPOblique.lean) control each phase $(n+1)\theta+jb$ using the real moments. The error in replacing this phase by $\theta+jb$ in the sine is at most $n\theta$. The corresponding weighted errors involve $W=\sum n p_{nj}$ and $V=\sum nj p_{nj}$. In particular this $W$ counts powers in excess of the first power of $z$. The right edge is excluded by a strict excess of the imaginary part.
* [Uniqueness](../Conjectures/KPIsolation.lean) uses two half-segments. If one root has real part at most $\eta-0.09$, the two Lipschitz bounds average to less than one. Two distinct roots would therefore lie near the right edge. One must have real part at least $\eta-0.021$, forcing $\theta<0.7$. Along the chord the imaginary part of the vertical derivative is then positive. Rolle's theorem applied to the imaginary part of the divided difference gives a contradiction.
* [Local inversion](../Conjectures/KPImplicit.lean) and [compactness](../Conjectures/KPCompactRoot.lean) propagate the solution over the open angles and supply continuous limits on the closed half-strip. [Reflection](../Conjectures/KPBranch.lean) gives the second half. At angle $\pi$ the roots agree by contraction and the derivative is nonsingular. The proof does not require simplicity at the critical corner.
* [Matching the original series](../Conjectures/KPCircle.lean) and [reconstructing the observable](../Conjectures/KPContinuation.lean) give $G=Cze^Y-(Y-U)$. The [boundary calculation](../Conjectures/KPReconstruct.lean) yields the jump on the positive ray.

The same data imply the [characteristic equations](../Conjectures/KPCharacteristic.lean). Differentiating the group recurrence removes one group. Keeping singletons in every positive cycle gives $B_m-B_{m-1}\ge r^m$. Consequently $T_m(r)\ge e^{-\eta}+r^{m+1}$. If $r$ were at most the unrestricted radius, monotonicity of both $T$ and $U$ would give $\eta\le\xi$ and $T_m(r)\le e^{-\xi}$. This contradicts the preceding inequality and proves [strict ordering](../Conjectures/KPRadii.lean).

## Reproduction

Run `sh verify.sh` for the library and its axiom audit. Run `python3 Supremum/check.py` for the large finite certificates, the endpoint tables, the unconditional theorem `KimPark.Sharp.sharp` and the explicit optimality statement `KimPark.Sharp.optimal_constant`. The final audit checks transitive dependencies and rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`.
