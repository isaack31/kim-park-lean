# Endpoint inequalities for finite palettes

This note gives the remaining mathematical argument for [the hypothesis of `sharp_of_finite_tests`](Conclusion.lean). It uses the two nested multiset constructions in [Kim and Park, Sections 3 and 4](https://arxiv.org/abs/2612.15972v1). Their limiting ratio motivates the candidate. A uniform strict upper bound requires a separate argument for every pair of indices.

**Verification boundary.** Lean constructs the [positive rows](../Conjectures/KPExpansion.lean), proves [uniqueness](../Conjectures/KPUniqueWeights.lean) and reduces the upper bound to [`FiniteTests`](../Conjectures/KPFiniteTests.lean) for each palette. Run `python3 verify_corners.py` from the repository root to check the rational inequalities below. The comparison of these rational numbers with the infinite series and the common estimate for $m\ge12$ are written arguments. Lean checks the passage from the endpoint inequalities to the exact critical equations and the estimates throughout the rectangle.

## 1. Positive rows

Fix $m\ge3$. Write $F_m$ and $T_m$ for the original counting series and set

$$
 U(s)=\sum_{k\ge2}\frac{T_m(s^k)}k,\qquad
 S(s)=\sum_{k\ge2}\frac{F_m(s^k)-1}k,\qquad
 E(u,s)=\exp\left(\sum_{k\ge2}u^k\frac{F_m(s^k)-1}k\right).
$$

For positive $s\le0.248$ the bound $8^n$ on the counts guarantees absolute convergence, even at $u=2$ and after one logarithmic derivative $\dot f=s\partial_s f$. Put $X=e^a$ and

$$
 B_j(X,s)=[u^j]\exp\left(uX+\sum_{k\ge2}u^k F_m(s^k)/k\right),\qquad
 \Phi(s,a)=U(s)+s B_m(X,s).
$$

Differentiating in $u$ gives exactly the finite [block recurrence](../Conjectures/KPBlockDerivative.lean). Its coefficients in $s,X$ are nonnegative. Here $s=r e^x$ in the Lean definition `Phi m r x a`. Let $c_{nj}$ be the coefficient of $s^{n+1}X^j$ in $\Phi$. Since $0\le j\le m$, the array $p_{nj}=c_{nj}s^{n+1}e^{ja}$ has finite moments through order four and total mass $\Phi(s,a)$. At $s=R=1.018r$ and $a=\eta$, multiplying by $e^{(n+1)u+jv}$ and summing gives $\Phi(Re^u,\eta+v)$ for $u,v<0$. These are the terms required by `Generates` in logarithmic coordinates. Denote the rows at $(r,\eta)$ and $(R,\eta)$ by $b$ and $t$. Termwise rescaling gives `Along b t 0`. This is the unique such pair with $j\le m$. Indeed, setting $u=(m+1)\log z$ and $v=\log z$ for $0<z<1$ gives a one-variable expansion in distinct powers $(m+1)(n+1)+j$. The Lean proof recovers each coefficient by continuity at zero after removing the lower powers. The moments are then unique by uniqueness of the sum. Consequently the formulas below apply to every supported outer row and its corresponding inner row.

Write $D_i=\partial_a^i\Phi$, $L_i=sX^i B_{m-i}$, setting $B_j=0$ for negative indices. Differentiating with respect to $X$ removes a group. Consequently

$$
 D_1=L_1,\quad D_2=L_1+L_2,\quad D_3=L_1+3L_2+L_3,\quad
 D_4=L_1+7L_2+6L_3+L_4.
$$

These are the raw moments of $j$. For $m=3$ the fourth formula has $L_4=0$.

## 2. Finding the critical parameters

For each row of `CENTRES` the [checker](../verify_corners.py) constructs a box $[a,b']\times[c,d]$ with half-widths $10^{-6}$ and $6\cdot10^{-6}$. Here $a,b'$ refer to radii. All boxes lie in $0<r<0.243$ and $0.59<\eta<0.622$. For $H(s,y)=\Phi(s,y)-y$ the tests give

$$
 D_1(b',c)<1<D_1(a,d),\qquad H(a,c)<0,
$$
$$
 H(b',c)+(d-c)\min(0,D_1(b',c)-1)>0.
$$

By convexity the tangent at $c$ bounds $H(b',\cdot)$ from below. The last inequality therefore gives strict positivity on the right side. Among the points in the box with $H\le0$, choose one with largest radius $r$. It exists by [compactness](../Conjectures/KPBoxMinimum.lean) and lies strictly to the left of $b'$. If $H(r,y)<0$ at any height in the interval, continuity would allow a slightly larger radius. Hence the minimum at $r$ is zero. By [monotonicity of the slope](../Conjectures/KPStationary.lean) the endpoint derivatives have opposite strict signs, so the minimizing height $\eta$ lies in $(c,d)$. This gives $\Phi(r,\eta)=\eta$ and $D_1(r,\eta)=1$ as proved in [`BoxTests.critical`](../Conjectures/KPBoxTests.lean).

To cover the whole box, use the three rows called $B,L,T$ in [`Opposite`](../Conjectures/KPFiniteTests.lean). They are evaluated at $(a,c)$, $(1.018a,c)$ and $(1.018b',d)$ respectively. Each weight increases weakly in both coordinates, as [proved by rescaling](../Conjectures/KPRowOrder.lean). For example, the test for the third moment compares an upper bound at $(1.018b',d)$ with $3.53$ times a lower bound at $(a,c)$.

## 3. Bounds uniform in the palette

For $3\le m\le11$ use the corresponding counts in every evaluation. The final box covers **all** $m\ge12$. The coefficients of the two counting series increase with the palette and stabilize at the [diagonal](../Conjectures/KPStable.lean). Thus the counts for 12 and the diagonal give lower and upper inputs respectively. To compare the outer block as well, factor

$$
 B_j(X,s)=\sum_{k=0}^j P_{j-k}(X) [u^k]E(u,s),\qquad
 P_j(X)=\sum_{i=0}^j\frac{(X-1)^i}{i!}.
$$

For $X\ge1$ the factors $P_j$ increase to $\exp(X-1)$. This justifies using $B_{12-i}$ for the lower bound on $B_{m-i}$, and $\exp(X-1+S)$ for the upper bound. The upper bound on $\dot B_{m-i}$ is $\exp(X-1+S)\dot S$. All terms are nonnegative. The special argument $X=0$ is treated separately below.

The tests for mass, slope and moments two through four are the corresponding inequalities in [`Opposite`](../Conjectures/KPFiniteTests.lean). For the two moments involving $n$ use

$$
 \sum n p_{nj}=\dot U-U+s\dot B_m,\qquad
 \sum nj p_{nj}=sX\dot B_{m-1}.
$$

In the subtraction at the upper outer corner one may use the lower evaluation of $U$ at $a$ by monotonicity. For the leading part of $D_2$, retaining only $n=0$ replaces each $B_j$ by $P_j$. Let $X_0$ be a rational lower bound on $e^c$ with $X_0\ge1$ and let $q=\min(m,12)$. The checker compares opposite corners by verifying

$$
 1.018a\left(X_0P_{q-1}(X_0)+X_0^2P_{q-2}(X_0)\right)
 \ge 0.957 D_2(1.018b',d).
$$

The left side bounds the leading part at $(1.018a,c)$ from below by monotonicity of $P_j$ in both arguments for $X\ge1$.

## 4. The signed leading term

The first two masses at $(a,c)$ are $\ell_0=aP_m(0)$ and $\ell_1=a e^c P_{m-1}(0)$. For $m\ge12$ the alternating series gives $P_j(0)\ge P_{11}(0)$ for $j\ge11$. The test $\ell_0+\ell_1\ge0.205$ supplies the pair bound.

At the upper outer radius $R=1.018b'$ put
$$
 W(X)=\dot U+R[B_m(X,R)-P_m(X)+\dot B_m(X,R)].
$$
This counts $(n+1)p_{nj}$ for $n>0$. Subtracting $P_m$ removes exactly the first degree in $s$, so the remainder is still increasing in $X\ge0$. At $X=e^d$ write $W=W(X)$ and $W_0=W(0)$. Using the lower inner row for the positive terms and the upper outer row for the negative terms, the signed [affine lower estimate](../Conjectures/KPShiftLeading.lean) sums to

$$
 \ell_0+z\ell_1-(1-z)W_0-zW.
$$

The checker verifies strict positivity at $z=1/4$ and $z=1$. This covers $z=e^{-0.65-\eta}$ as $e^{0.65+d}\le4$. For finite cases use the block recurrence at $X=0$ to evaluate $W_0$. For the common case $m\ge12$, let $S_2=\log E(2,R)$ and bound the series by their diagonal counts. With $A=e^S(1+\dot S)-1$ the two upper bounds are

$$
 W\le\dot U+R e^{X-1} A,\qquad
 W_0\le\dot U+\frac R2\left[A+2^{-12}e^{S_2}(1+\dot S_2)\right].
$$

Indeed $0\le P_j(0)\le1/2$ for every $j\ge1$, and $P_0(0)=1$. The last coefficient of $E+\dot E$ is bounded by $2^{-m}$ times the value at $u=2$ by positivity. This handles the only exceptional term.

## 5. Rounding and the omitted ranges

[The script](../verify_corners.py) checks the first 60 coefficients in two ways and uses $2\le k\le40$. At $s=0.248$, $x=8s^2$, even the larger sums with weights $2^k n$ have omitted tails bounded by

$$
 \frac{4x^{61}(61-60x)}{(1-x)^2(1-2s)}
 +\frac{8(2s)^{41}}{(1-8s^{41})^2(1-2s)}.
$$

Sum first in $k$ for the tail $n>60$ and first in $n$ for $k>40$. Downward rounding of each retained monomial to multiples of $10^{-30}$ costs at most $10^{-30}2^{41}\sum_{n=1}^{60}n$. The total is less than $10^{-9}$. This error also bounds each individual level before multiplication by $k$ in Newton's recurrence. For each exponential the argument is checked to be in $[0,2]$. The Taylor sum through degree 22 is a lower bound. Twice the first omitted term bounds the remainder by a geometric comparison. All arithmetic after rounding uses exact fractions.

These comparisons and the identification of the coefficients in Section 1 give the inequalities in `FiniteTests` for every $m\ge3$. [The remaining implications](Continuation.md) are checked in Lean, including the passage from two radii to all interior arguments.
