# Certifying the endpoint inequalities in Lean

[The final theorem](Sharp.lean) uses nine rectangles. There is one for each of $3\le m\le10$ and a single rectangle for all $m\ge11$. The formal proof does not differentiate the series radially. It evaluates a positive expansion at nearby radii and bounds the error after truncating the block recurrence. The [separate rational check](Corners.md) uses ten rectangles and a different argument.

## Turning moments into scalar evaluations

Use the notation of [the series calculation](Corners.md#1-positive-rows). For a fixed palette $m$, let $p_{nj}$ be the weights at radius $s$ and height $y$. They include the powers $s^{n+1}e^{jy}$. Write $D_k(s,y)=\sum_{n,j}p_{nj}j^k$, with $j^0=1$, and $X=e^y$. In particular $D_0=\Phi$. For $i\le m$ let $L_i=sX^iB_{m-i}(X,s)$ and put $L_i=0$ for $i>m$. [Differentiating the block recurrence](../Conjectures/KPMarking.lean) gives $\partial_y L_i=iL_i+L_{i+1}$. [Repeated vertical differentiation](../Conjectures/KPWeightJets.lean) identifies the first four raw moments with

$$
L_1,\qquad L_1+L_2,\qquad L_1+3L_2+L_3,\qquad L_1+7L_2+6L_3+L_4.
$$

At every test point the radius is positive and at most $1/4$. For $0<v\le1$ and each sampled factor $q$, [rescaling](../Conjectures/KPSamples.lean) gives

$$
H_k(q,v)=\frac{D_k(sq,y+\log v)}q
        =\sum_{n,j}p_{nj}q^n v^j j^k.
$$

The largest evaluation has radius $1.01\cdot1.018b$ and height $d$, where $b$ and $d$ are the right and top coordinates of the box. Start there and shrink by $1/1.01$. The resulting identity gives the probe at $q=1.01$ by multiplication. All other probes have $q\le1$ and follow by direct restriction.

## Radial estimates and the signed term

Put $g=1.01$ and $\varepsilon=10^{-4}$. Bernoulli's inequality yields the [two radial bounds](../Conjectures/KPSecants.lean)

$$
\sum_{n,j}np_{nj}j^k\le 100\left(H_k(g,1)-D_k(s,y)\right),\qquad k=0,1.
$$

At the lower outer corner, $H_2(\varepsilon,1)-\varepsilon D_2(s,y)$ bounds $\sum_j p_{0j}j^2$ from below. Indeed $\varepsilon^n\le \varepsilon$ for $n>0$. In the subtracted term we can further replace $D_2$ by its value at the upper outer corner.

At the lower inner corner put $U=H_0(\varepsilon,\varepsilon)$, $V=H_0(\varepsilon,0.01)$ and $M=D_0(s,y)$. [The first two masses](../Conjectures/KPProbeFront.lean) obey

$$
p_{00}\ge A_0=U-\varepsilon M,\qquad
p_{00}+p_{01}\ge A_2=100V-99U-0.01M.
$$

For the second bound, the coefficient in $100V-99U$ is one at $(0,0)$ and at most one at $(0,1)$. Every other coefficient is at most $0.01$. At the upper outer corner set

$$
W(v)=101H_0(g,v)-100H_0(1,v)-H_0(\varepsilon,v)+\varepsilon D_0(s,y).
$$

Then $W(v)\ge\sum_{n>0,j}(n+1)p_{nj}v^j$. The first two terms dominate the factor $n+1$ by Bernoulli's inequality, and the last two correct for the removed degree. Thus a lower bound for the signed quantity at $z=1/4$ and $z=1$ is

$$
(1-z)(A_0-W(\varepsilon))+z(A_2-W(1)).
$$

For $j=0$ the two upper weights add to one. For $j>0$ the weight $(1-z)\varepsilon^j+z$ is at least $z$. [PointTests.tests](../Conjectures/KPPointTests.lean) combines these inequalities with the signs of the defect, its slope and the moment comparisons. There are twelve evaluations per rectangle.

## One tail estimate for every larger palette

Hold the palette fixed. Let $B_j$ denote the block of capacity $j$ and let $A_1=X$, $A_i=F_m(s^i)$ for $i\ge2$. The recurrence is $j B_j=\sum_{i=1}^j A_i B_{j-i}$. Write $\Delta_0=1$ and $\Delta_j=B_j-B_{j-1}$ for $j>0$. [Subtracting successive identities](../Conjectures/KPBlockTail.lean) yields

$$
j\Delta_j=\sum_{i=1}^j(A_i-1)\Delta_{j-i}.
$$

At the sampled points $0<X\le2$, so $|A_1-1|\le1$. For $i\ge2$ the [normalized forest sums](../Conjectures/KPGrowthBound.lean) satisfy $\sum_{n\ge1}f_n^{(m)}8^{-n}\le 1/2$. Consequently $A_i-1\le (8s^i)/2\le4^{1-i}$. First use the recurrence to get $|\Delta_j|\le1$. This gives $|\Delta_j|\le8\cdot2^{-j}$ through $j=3$. For $j\ge4$ the induction step uses $\sum_{i=1}^j4^{1-i}2^i\le4\le j$. Summing this [geometric bound](../Conjectures/KPPaletteTail.lean) gives

$$
|B_j-B_N|\le 8\cdot 2^{-N}\qquad (j\ge N).
$$

For $m\ge11$, each of $B_{m-k}$, $0\le k\le4$, is enclosed using the indices from $11-k$ through $34$, with error at most $8\cdot2^{-34}<5\cdot10^{-10}$. This argument varies the capacity within one palette. The independent [comparison between palettes](BoxBridge.lean) bounds the input counts below by palette 11 and above by the stabilized diagonal. No monotonicity of $B_j$ in $j$ at small $X$ is needed.

## What the kernel verifies

* [The input prefixes](BoxBridge.lean) are extracted from the proofs of the counting recurrences through order 1451. Each test uses 56 coefficients of each series.
* [The integer grid](../Conjectures/KPShortGrid.lean) has spacing $10^{-15}$. In the cycle sum the powers have exponents $(k+2)(j+1)$ for $0\le k<25$ and $0\le j<56$. If $(2k+1)(j+1)\ge50$, the summand is at most $2^{-50}<10^{-15}$ by the count bound. Both this omission and rounding down a retained summand cost at most one grid unit. The total allowance including infinite tails is 57 units per level and 1430 for the cycle sum.
* [Newton inequalities](../Conjectures/KPRowTable.lean) check integer bounds at each capacity using positivity of the original recurrence. [The five selected blocks](../Conjectures/KPBlockSlots.lean) give the moment enclosures via [evaluate](../Conjectures/KPEvaluation.lean). The large-palette error allowance is 500000 grid units.
* [The generator](boxes.py) supplies coordinates and tables. [One proof](BoxProof.lean) applies to all rectangles. It uses [Taylor bounds](../Conjectures/KPInterval.lean) on the two exponentials, checks all twelve evaluations against the input prefixes and transfers the rational comparisons to the real inequalities. [The final audit](Sharp.lean) rejects any transitive axiom outside `propext`, `Classical.choice` and `Quot.sound`.

Run `python3 Supremum/check.py` from the repository root. The generated inputs under `tmp/sup` can be inspected after the run. The theorem statements and proofs combining all palettes are in [Sharp.lean](Sharp.lean).
