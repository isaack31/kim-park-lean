# Optimal bounds on the increments of the Kim–Park ratios

For the [quotient counts](../Conjectures/KPComplete.lean#L144) of locally coloured rooted trees and forests, write

$$
q_m(n)=\frac{t_n^{(m)}}{f_{n-1}^{(m)}},\qquad
I_m(n)=n^2\big(q_m(n+1)-q_m(n)\big).
$$

**Theorem.** For integers $m\ge3$ and $n\ge2$,

$$
\frac{25}{42}\le I_m(n)\le\frac{480}{133}.
$$

Equality on the left holds exactly at $(m,n)=(4,5)$ and equality on the right exactly at $(4,6)$. Both inequalities are strict for the unrestricted palette. The order restriction matters since $q_m(1)=q_m(2)=1$.

[Kim and Park, Conjecture 4.2](https://arxiv.org/pdf/2612.15972v1#page=16) concerns the values of $q_m(n)$. [Sniper, note 28, Theorem 2](https://github.com/FlareZ123/sniper/blob/4794347112102c414fcc5e3c8230c95cddf21d65/problems/kim-park-locally-colored-forest-inequalities/im-results/hankel-and-sharp-upper-agent28.md) gives a uniform asymptotic expansion implying eventual strict increase. [Theorem 1 of our paper](../paper/kim-park-ratios.tex) gives $1/100<I_m(n)<20$ at every order $n\ge2$.

We use the paper's critical point, slit continuation and coefficient estimates to determine both optimal constants. All terminating decimals denote exact rationals. The [Lean proof](Growth.lean#L16) includes these prerequisites.

## The two equalities and the finite range

Three successive ratios for four colours give both constants.

$$
q_4(5)=\frac{25}{14},\qquad q_4(6)=\frac{76}{42},\qquad q_4(7)=\frac{254}{133}.
$$

Thus $25(q_4(6)-q_4(5))=25/42$ and $36(q_4(7)-q_4(6))=480/133$. [GrowthBridge](GrowthBridge.lean#L35) derives the six counts from the small recurrence certificate.

For $2\le n\le2200$ the [finite proof](GrowthFinite.lean) checks strict inequalities at all other pairs. For $3\le m\le17$ it uses each palette separately. For $m\ge18$ the counts increase weakly with the size of the palette. Put

$$
L_j=\frac{t_j^{(18)}}{f_{j-1}^{(\infty)}},\qquad
U_j=\frac{t_j^{(\infty)}}{f_{j-1}^{(18)}}.
$$

Then $L_j\le q_m(j)\le U_j$. It suffices to check

$$
\frac{25}{42}<n^2(L_{n+1}-U_n),\qquad
n^2(U_{n+1}-L_n)<\frac{480}{133}.
$$

This argument needs no monotonicity of the ratios in $m$. The kernel verifies the recurrences, the positive denominators and the integer comparisons. Together with the two exact evaluations there are $16\cdot2199=35184$ pairs of comparisons. The [GMP program](check_increments.cpp) independently checks this range.

## Two bounds on the cut

Fix a finite $m\ge3$ and omit its subscript. In the notation of Sections 2–5 of the paper, $\eta=\log F(r)$ at the radius $r$, $C=1/(r e^\eta)$ and $2\le C\le2.33$. For $s=r(1+\delta)$, $0<\delta\le0.018$, write

$$
\log F(s+i0)=a+ib,\quad h=\eta-a,\quad u=\frac{\delta}{1+\delta},
\quad p=\frac{b}{\sqrt\delta},\quad D=(1+\delta)e^{-h}\frac{\sin b}{b}-1 .
$$

The imaginary parts of $T$ and $CzF-T$ on the upper lip are $b$ and $bD$. We will use the sharper estimates

$$
0.686\le p\le0.763,\qquad 0.69u\le D\le0.86u. \tag{1}
$$

Let $d_j=\partial_y^j\Phi(s,\eta)$ and $s_j=\partial_y^j\Phi(s,a)$, including $j=0$. The [rational tests](GrowthBox.lean) give constants $\ell,v$ such that

$$
\begin{aligned}
(0.0111+\ell d_2/2)\delta &\le d_0-\eta
 \le v(d_2/2-0.005d_3-0.000625d_4)\delta,\\
(0.08d_2+v d_3/6)\delta &\le d_1-1
 \le \big[0.20(d_2-0.01d_3)+\ell(d_3/6-d_4/150)\big]\delta .
\end{aligned} \tag{2}
$$

| $m$ | $3$ | $4$ | $5$ | $6$ | $\ge7$ |
|---|---:|---:|---:|---:|---:|
| $\ell$ | 0.530 | 0.471 | 0.471 | 0.471 | 0.471 |
| $v$ | 0.582 | 0.540 | 0.530 | 0.523 | 0.5223 |

Here is how finitely many samples give (2) on the whole interval. At $s=r$ the mass and first moment are $\eta$ and $1$. Each radial monomial is increasing and convex, so the slopes from $0.99r$ to $r$ and from $r$ to $1.018r$ bound each intermediate forward slope from $r$. Bound the remaining moments by their values at opposite corners of the critical point box. This adds [one sample per box](witness.py) to the nine existing certificates for $m=3,\ldots,10$ and $m\ge11$. [GrowthBand](GrowthBand.lean) proves the interpolation.

The original bounds give $0\le h\le0.01$, $0<b\le0.12$, $d_1\le1+1.11\delta$. We also have $d_2\ge2.43$, $d_3\le3.53d_2$, $d_4\le16d_2$. In the positive exponential expansion, moving from $\eta$ to $a$ multiplies the term of index $j$ by $e^{-jh}$. Hence $d_j-hd_{j+1}\le s_j\le d_j$ and

$$
h s_{j+1}\le d_j-s_j\le h d_{j+1}\qquad(j=0,1).
$$

The imaginary fixed point equation gives $s_1\ge1$. Consequently

$$
d_0-\eta-0.0111\delta\le s_0-a\le d_0-\eta .
$$

Taking real and imaginary parts of $\Phi(s,a+ib)=a+ib$ and using the cosine and sine bounds gives

$$
\begin{aligned}
s_2 b^2/2-s_4 b^4/24 &\le s_0-a\le s_2 b^2/2,\\
(s_3/6-s_4 b/24)b^2 &\le s_1-1\le s_3 b^2/6 .
\end{aligned}
$$

For the second line use $x-x^3/6\le\sin x\le x-x^3/6+x^4/24$ for $x\ge0$. The upper bound follows from the fifth-degree bound for $x\le4$ and from $\sin x\le x$ thereafter.

In the first line $b^2\le0.015$ and $s_2\ge d_2-0.01d_3$. Thus (2) gives $\ell\delta\le b^2\le v\delta$. In the second line $s_3/6-s_4b/24\ge d_3/6-d_4/150\ge0$. Subtract the bounds on $s_1-1$ from those on $d_1-1$ in (2) and use $hs_2\le d_1-s_1\le hd_2$. This gives $0.08\delta\le h\le0.20\delta$. Now

$$
1-0.20\delta\le e^{-h}\le1-0.079\delta,\qquad
1-0.097\delta\le\frac{\sin b}{b}\le1-0.078\delta .
$$

Substitution gives (1), using $u\le\delta\le1.018u$. See [GrowthLip](GrowthLip.lean).

## Controlling the difference of two ratios

Take $n\ge2200$, $k=1/n^2$ and let $E$ denote expectation on the cut under the density $w/W$, where

$$
w=\frac{\sqrt\delta}{(1+\delta)^{n+1}},\quad W=\int_0^{0.018}w\,d\delta .
$$

The [truncated moment estimates](GrowthBeta.lean) give $1.499/n\le X=E[u]\le1.5/n$ and $3.74k\le Y=E[u^2]\le3.75k$. Set

$$
A=E[p],\quad Q=E[pu],\quad B=E[pD],\quad Z=E[puD],\qquad c=Q/A .
$$

The important cancellation is $E[p(u-c)]=0$. It implies

$$
Z-cB=E[p(u-c)(D-0.775c)] .
$$

By (1), $|D-0.775u|\le0.085u$. Apply
$0.085u|u-c|\le0.068(u-c)^2+0.0265625u^2$.
Writing $V=E[p(u-c)^2]$ gives

$$
0.707V-0.0203Y\le Z-cB\le0.843V+0.0203Y .
$$

For the lower bound use $V\ge0.686(Y-X^2)$. For the upper bound $c$ minimizes $E[p(u-x)^2]$ over $x$. Substituting $d=1.5/n$ in its place yields $V\le0.763(Y-2dX+d^2)$. Thus

$$
\begin{aligned}
Z-cB&\ge0.4647Y-0.485X^2\ge0.646728k,\\
Z-cB&\le0.66351Y-0.64321(2dX-d^2)\le1.04286963k .
\end{aligned}
$$

Multiplying by $A$ proves the [determinant bounds](GrowthCovariance.lean)

$$
0.64Ak\le AZ-QB\le1.043Ak .
$$

Finally let $a_j=\pi r^j t_j/W$ and $v_j=\pi r^j(C f_{j-1}-t_j)/W$. The [contour estimate](GrowthTrace.lean) approximates $(a_n,a_{n+1},v_n,v_{n+1})$ by $(A,A-Q,B,B-Z)$ with error at most $k/1000$ in each entry. The same $W$ occurs in both orders because increasing the order multiplies the integrand by $1-u$.

By (1), $0.686\le A\le0.763$ and $0\le D\le u\le1$. Thus the [four moments](GrowthDet.lean) satisfy

$$
0\le Z\le B\le Q\le0.763X\le1.2/n\le0.001.
$$

Each ideal entry has absolute value at most one. Perturbing all four entries changes the determinant by at most $0.005k$. We keep a factor $A$ in the upper bound so it cancels against the denominator.

$$
\begin{aligned}
0.4k&\le a_{n+1}v_n-a_nv_{n+1}\le1.051Ak,\\
0.68A&\le(a_n+v_n)(a_{n+1}+v_{n+1})\le1 .
\end{aligned}
$$

Indeed, both denominators are at most one. They are at least $A-0.002$ and $0.683$, respectively, and $0.683(A-0.002)\ge0.68A$. Since $q_m(j)=Ca_j/(a_j+v_j)$, [GrowthTransfer](GrowthTransfer.lean) gives

$$
\frac{25}{42}<0.8\le I_m(n)
 \le\frac{2.33\cdot1.051}{0.68}<\frac{480}{133}.
$$

This rules out any further equality. For each fixed $n\ge2$, taking $m=n+3$ realizes both unrestricted ratios by stabilization and excludes the palette of size four. This proves the [strict unrestricted bounds](Growth.lean#L65).

## Distance to the limit

**Corollary.** For $m\ge3$ or $m=\infty$, let $C_m=1/(r_m F_m(r_m))$ be the limit in [Theorem 1](../paper/kim-park-ratios.tex). For every $n\ge2$,

$$
\frac{25}{42n}<C_m-q_m(n)<\frac{480}{133(n-\tfrac12)}.
$$

**Proof.** Write $a=25/42$ and $b=480/133$. The increment bounds and two strict comparisons give

$$
\begin{aligned}
\frac{a}{n}-\frac{a}{n+1}
&=\frac{a}{n(n+1)}<\frac{a}{n^2}\le q_m(n+1)-q_m(n),\\
q_m(n+1)-q_m(n)
&\le\frac{b}{n^2}<\frac{b}{n^2-\tfrac14}
=\frac{b}{n-\tfrac12}-\frac{b}{n+\tfrac12}.
\end{aligned}
$$

Thus $L_n=q_m(n)+a/n$ increases strictly and $U_n=q_m(n)+b/(n-\tfrac12)$ decreases strictly. Both tend to $C_m$, so

$$
L_n<L_{n+1}\le C_m\le U_{n+1}<U_n.
$$

This proves the strict bounds even at $(4,5)$ and $(4,6)$. The argument does not establish optimal constants for the error.

Lean proves the [comparison for convergent sequences satisfying the increment bounds](GrowthLimit.lean#L13) and applies it to [finite palettes](GrowthComplete.lean#L52) and [the unrestricted model](GrowthComplete.lean#L67). See the [reproduction instructions](README.md) for the Lean checks and the independent finite calculation.
