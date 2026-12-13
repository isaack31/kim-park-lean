# From real generating functions to the contour estimate

The theorem [`continuation_of_real_data`](../Conjectures/KPFromReal.lean) constructs the function used by the coefficient transfer. Fix a palette size $m$, a positive radius $r$, and a real number $\eta$. Assume `RealData m r η` as detailed below. For any $0\le C\le2.33$, Lean constructs a function $G$ on the closed log-annulus

$$
0\le \operatorname{Re}w\le \log(1.018),\qquad
0\le \operatorname{Im}w\le 2\pi,\qquad z=r e^w.
$$

It proves continuity on the rectangle, holomorphy in its interior, the counting-series trace on the inner edge and the bound $|G|\le3$ on the outer edge. It identifies the difference across the cut as $2iJ(\delta)$ for $\delta=e^{\operatorname{Re}w}-1$ and proves the estimates in `Lip`. This is the domain needed for [contour deformation](../Conjectures/KPContour.lean).

## What remains to prove on the real axis

The following are hypotheses of the current Lean theorem.

1. [`RealCircle`](../Conjectures/KPRealCircle.lean) requires $0<r\le0.25$, $F(r)=e^\eta$ as a convergent sum and the forest and tree identities at $0<z<r$. The identities are written using the complex functions evaluated at real arguments. The tree sum on the circle follows from forest convergence.
2. [`RealData`](../Conjectures/KPFromReal.lean) requires $0.59\le\eta\le0.622$ and [`RealRows`](../Conjectures/KPRealRows.lean). For each $0\le x\le\log(1.018)$ and $a\le\eta$, put $s=re^x$. The required nonnegative weights $p_{nj}$ represent the terms in $z^{n+1}e^{jy}$ at $(s,a)$. Their generating identity is tested at smaller real arguments $(se^u,a+v)$ for $u,v<0$. The target of this identity is the [actual implicit map](../Conjectures/KPPhi.lean) built from the quotient counts.
3. The weights must satisfy [`Radial`](../Conjectures/KPRadial.lean). In particular $M=\sum p_{nj}$ and $d_i=\sum j^i p_{nj}$ for $1\le i\le4$. The bounds include the critical minimum, growth away from the critical radius, first-power contributions and moment ratios. All of these statements are uniform in the indicated real ranges. The numerical estimates of the [supplement](../paper/supremum.tex) use the stronger $r\le0.243$ to ensure $1.018r<0.248$.

The [final theorem](Conclusion.lean) also needs the equations for the unrestricted point and its numerical bracket. No existence theorem for these inputs is claimed here.

## How the continuation is constructed

* [The cycle series](../Conjectures/KPHolomorphicCycles.lean) converge normally for $|z|<0.26$ by the proved $8^n$ coefficient bound. Lean obtains holomorphy of the finite cycle polynomial and of the implicit map. The [identity principle](../Conjectures/KPIdentity.lean) lifts the two real identities to the inner circle. Applying it in each variable also gives the complex expansion from the real weights. [Vertical differentiation](../Conjectures/KPVertical.lean) uses the first moment.
* [Angular estimates](../Conjectures/KPOblique.lean) control each phase $(n+1)\theta+jb$ using the real moments. The error in replacing this phase by $\theta+jb$ in the sine is at most $n\theta$. The corresponding weighted errors involve $W=\sum n p_{nj}$ and $V=\sum nj p_{nj}$. In particular this $W$ counts powers in excess of the first power of $z$. The right edge is excluded by a strict excess of the imaginary part.
* [Uniqueness](../Conjectures/KPIsolation.lean) uses two half-segments. If one root has real part at most $\eta-0.09$, the two Lipschitz bounds average to less than one. Two distinct roots would therefore lie near the right edge. One must have real part at least $\eta-0.021$, forcing $\theta<0.7$. Along the chord the imaginary part of the vertical derivative is then positive. Rolle's theorem applied to the imaginary part of the divided difference gives a contradiction.
* [Local inversion](../Conjectures/KPImplicit.lean) and [compactness](../Conjectures/KPCompactRoot.lean) propagate the solution over the open angles and supply continuous limits on the closed half-strip. [Reflection](../Conjectures/KPBranch.lean) gives the second half. At angle $\pi$ the roots agree by contraction and the derivative is nonsingular. The proof does not require simplicity at the critical corner.
* [Matching the original series](../Conjectures/KPCircle.lean) and [reconstructing the observable](../Conjectures/KPContinuation.lean) give $G=Cze^Y-(Y-U)$. The [boundary calculation](../Conjectures/KPReconstruct.lean) yields the jump on the positive ray.

The same data imply the [characteristic equations](../Conjectures/KPCharacteristic.lean). Differentiating the group recurrence removes one group. Keeping singletons in every positive cycle gives $B_m-B_{m-1}\ge r^m$. Consequently $T_m(r)\ge e^{-\eta}+r^{m+1}$. If $r$ were at most the unrestricted radius, monotonicity of both $T$ and $U$ would give $\eta\le\xi$ and $T_m(r)\le e^{-\xi}$. This contradicts the preceding inequality and proves [strict ordering](../Conjectures/KPRadii.lean).

## Reproduction

Run `sh verify.sh` for the library and its axiom audit. Run `python3 Supremum/check.py` for the large finite certificates and the combined theorem `KimPark.Sharp.sharp_of_real_data`. The axiom audit checks the transitive dependencies of the proofs. It does not discharge the hypotheses listed above.
