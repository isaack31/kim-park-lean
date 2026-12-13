"""Exact endpoint tests for the finite-palette reduction in KPFiniteTests.

See Supremum/Corners.md for the analytic implications. This check is
separate from the Lean kernel audit. All comparisons use fractions.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial

import verify_trees as counts
from verify_supremum import exp_bounds

# Centres of rational boxes, in units of 10^(-8). The last row is used
# for all m >= 12 by bounding every positive cycle at 12 and infinity.
CENTRES = {
    3: (24268910, 61208700), 4: (23964233, 59575398),
    5: (23891585, 59161126), 6: (23874088, 59057297),
    7: (23869886, 59031836), 8: (23868880, 59025684),
    9: (23868640, 59024209), 10: (23868583, 59023856),
    11: (23868569, 59023772), 12: (23868566, 59023752),
}
N, K = 60, 40
GRID = 10**30
ERROR = Q(1, 10**9)
GROWTH = Q("1.018")
LIMIT = Q(".248")


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def exp(x, upper):
    y = exp_bounds(x)[int(upper)]
    # Limit sizes even when one exponential occurs inside another.
    return Q(y * GRID // 1 + int(upper), GRID)


def tails():
    # c_n <= 8^n. Cover both ordinary and dotted sums and the tilt u=2.
    s = LIMIT
    x = 8*s*s
    a = 4*x**(N+1)*(N+1-N*x) / ((1-x)**2 * (1-2*s))
    b = 8*(2*s)**(K+1) / ((1-8*s**(K+1))**2 * (1-2*s))
    rounding = Q(sum(range(1, N+1)) * 2**(K+1), GRID)
    require(a+b+rounding < ERROR, "cycle tail")


@lru_cache(maxsize=None)
def coefficients(m):
    old = counts.N
    try:
        counts.N = N
        f, b = counts.checked_series(m)
        return f[1:], b[:N]
    finally:
        counts.N = old


def levels(seq, s):
    """Lower sums (F(s^k)-1)/k and their s d/ds transforms, or T in place of F-1."""
    require(0 < s <= LIMIT, "outside the certified disc")
    levels = [(Q(0), Q(0))] * 2
    for k in range(2, K+1):
        a, b = s.numerator**k, s.denominator**k
        p = q = 1
        val = dot = 0
        for n, c in enumerate(seq, 1):
            p *= a
            q *= b
            z = c * p * GRID // q
            val += z
            dot += n*z
        levels.append((Q(val, k*GRID), Q(dot, GRID)))
    return levels


@lru_cache(maxsize=None)
def auxiliary(m, s):
    f, b = coefficients(m)
    require(len(f) == len(b) == N, "coefficient count")
    return levels(f, s), levels(b, s)


def total(rows, upper, tilt=1):
    return tuple(sum(tilt**k * row[j] for k, row in enumerate(rows)) + upper*ERROR
                 for j in (0, 1))


def base(m, X):
    return sum((X-1)**k / factorial(k) for k in range(m+1))


class Evaluation:
    """One-sided bounds at a specified rational (s, X), X=exp(y)."""

    def __init__(self, m, s, X, upper):
        self.m, self.s, self.X = m, s, X
        self.large = upper and m == 12
        self.upper = upper
        levels_f, levels_t = auxiliary(None if self.large else m, s)
        self.U, self.dU = total(levels_t, upper)
        self.S, self.dS = total(levels_f, upper)
        self.f = levels_f
        if self.large:
            require(1 <= X, "unrestricted comparison needs X >= 1")
            limit = exp(X-1+self.S, True)
            self.B = [limit]*(m+1)
            self.dot = [limit*self.dS]*(m+1)
        else:
            # At k=1 the input is X. For k>=2 it is 1 + k * level[k].
            value = [0, X] + [1+k*(levels_f[k][0]+upper*ERROR) for k in range(2, m+1)]
            radial = [0, 0] + [k*(levels_f[k][1]+upper*ERROR) for k in range(2, m+1)]
            self.B, self.dot = [Q(1)], [Q(0)]
            for j in range(1, m+1):
                self.B.append(sum(value[k]*self.B[j-k] for k in range(1, j+1))/j)
                self.dot.append(sum(radial[k]*self.B[j-k]+value[k]*self.dot[j-k]
                                    for k in range(1, j+1))/j)
        L = [s * X**i * self.B[m-i] if i <= m else 0 for i in range(5)]
        self.M = self.U + L[0]
        self.D1 = L[1]
        self.D2 = L[1] + L[2]
        self.D3 = L[1] + 3*L[2] + L[3]
        self.D4 = L[1] + 7*L[2] + 6*L[3] + L[4]

    def remainder(self):
        """Upper bounds for the dotted nonlinear part at X and at 0."""
        require(self.upper, "upper endpoint required")
        s, X, m = self.s, self.X, self.m
        if not self.large:
            empty = Evaluation(m, s, Q(0), True)
            return (self.dU + s*(self.B[m]+self.dot[m]-base(m, X)),
                    self.dU + s*(empty.B[m]+empty.dot[m]-base(m, Q(0))))
        # At X=0, P_j(0)<=1/2 for j>=1. Bound the last coefficient E_m
        # of the repetition factor by evaluating its positive series at 2.
        extra = exp(self.S, True)*(1+self.dS)-1
        S2, dS2 = total(self.f, True, 2)
        last = exp(S2, True)*(1+dS2)/2**m
        return (self.dU+s*exp(X-1, True)*extra, self.dU+s*(extra+last)/2)


def check_box(m, r, y):
    a, b = Q(r-100, 10**8), Q(r+100, 10**8)
    c, d = Q(y-600, 10**8), Q(y+600, 10**8)
    require(0 < a < b <= Q(".243") and GROWTH*b < LIMIT and Q(".59") < c < d < Q(".622"), "box")
    X0, X1 = exp(c, False), exp(d, True)
    low = Evaluation(m, a, X0, False)
    high = Evaluation(m, b, exp(c, True), True)
    require(high.D1 < 1 < Evaluation(m, a, exp(d, False), False).D1, "stationary height")
    require(Evaluation(m, a, exp(c, True), True).M < c, "left minimum")
    right = Evaluation(m, b, X0, False)
    require(right.M-c+min(0, right.D1-1)*(d-c) > 0, "right tangent")

    out = Evaluation(m, b*GROWTH, X1, True)
    require(out.M <= c+Q(".77")*Q(".018"), "mass")
    require(out.D1 <= 1+Q("1.11")*Q(".018"), "slope")
    require(Q("2.43") <= low.D2 and out.D2 <= 3, "second moment")
    require(out.D3 <= Q("3.53")*low.D2, "third moment")
    require(out.D4 <= 16*low.D2, "fourth moment")
    require(out.dU-low.U+out.s*out.dot[m] <= Q(".16"), "radial")
    require(out.s*X1*out.dot[m-1] <= Q(".14"), "mixed")
    # Compare degree one at the lower outer corner with the entire
    # second moment at the upper outer corner.
    square = a*GROWTH*(X0*base(m-1, X0) + X0**2*base(m-2, X0))
    require(square >= Q(".957")*out.D2, "leading square")

    # Lower bounds for the coefficients (n,j)=(0,0),(0,1).
    l0 = a*base(m if m < 12 else 11, Q(0))
    l1 = a*X0*base(m-1, Q(0))
    require(l0+l1 >= Q(".205"), "first two")
    w, w0 = out.remainder()
    require(l0+l1 > w, "upper front")
    require(exp(Q(".65")+d, True) <= 4, "front range")
    require(l0+l1/4 > (3*w0+w)/4, "lower front")


if __name__ == "__main__":
    tails()
    require(set(CENTRES) == set(range(3, 13)), "palette coverage")
    for m, centre in CENTRES.items():
        check_box(m, *centre)
        print(f"Passed  m{' >= ' if m == 12 else ' = '}{m}")
