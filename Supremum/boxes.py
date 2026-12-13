"""Untrusted witnesses for the endpoint part of the Lean proof.

All open-ended comparisons (including the case m >= 11) are proved by
general lemmas. Every integer comparison is checked by kernel reduction.
"""
from fractions import Fraction as Q
from functools import lru_cache

import verify_trees as counts
from verify_corners import CENTRES
from verify_supremum import exp_bounds

D = 10**15
GROW = Q(101, 100)
OUTER = Q(1018, 1000)
EPS = Q(1, 10000)


def pack(vector):
    if any(n < 0 or n >= 2**192 for n in vector):
        raise ArithmeticError("invalid coefficient field")
    return sum(n << (192*j) for j, n in enumerate(vector))


def tuple_lean(ns):
    return "⟨" + ",".join(map(str, ns)) + "⟩"


def coord(r):
    n = r*D
    if n.denominator != 1:
        raise ArithmeticError("radius off the certificate grid")
    return int(n)


def real(r):
    a = coord(r)
    return f"{a//D}.{a%D:015d}".rstrip("0")


@lru_cache(maxsize=None)
def prefix(m):
    old = counts.N
    try:
        counts.N = 56
        f, b = counts.checked_series(m)
        return tuple(f[1:]), tuple(b[:56])
    finally:
        counts.N = old


def layer(a, v, k):
    return sum(x*D*a**n // ((k+2)*D**n)
               for j, x in enumerate(v, 1) if (2*k+1)*j < 50
               for n in [j*(k+2)])


def table(c, a, x, upper):
    f, b = prefix(None if upper and c == 11 else c)
    stop = 34 if c == 11 else c
    factors = [x] + [D+(k+2)*(layer(a, f, k)+57*upper) for k in range(stop-1)]
    blocks = [D]
    for j in range(1, stop+1):
        right = sum(factors[i]*blocks[j-1-i] for i in range(j))
        blocks.append((right + (D*j-1)*upper)//(D*j))
    if c == 11:
        slots = [(max(blocks[c-k:])+500000 if upper else min(blocks[c-k:])-500000)
                 for k in range(5)]
    else:
        slots = [blocks[max(0, c-k)] for k in range(5)]
    full = sum(layer(a, b, k) for k in range(25)) + 1430*upper
    p, q, r, s, t = [(a*x**k*z // D**(k+1) if k <= c else 0)+upper
                     for k, z in enumerate(slots)]
    return [pack(factors), pack(blocks), pack(slots)], [
        full+p, q, q+r, q+3*r+s, q+7*r+6*s+t]


def exponential(y):
    l, u = exp_bounds(y)
    return int(l*D)-10000, int(u*D)+10000


def box(c):
    r, y = CENTRES[c]
    # The last box also contains all larger capacities.
    return (Q(r-100, 10**8), Q(r+100, 10**8), Q(y-600, 10**8), Q(y+600, 10**8))


def sample(c, radius, height, k=1):
    a = coord(radius)
    x, X = exponential(height)
    if k > 1:
        x, X = x//k, X//k+1
    left, lower = table(c, a, x, False)
    right, upper = table(c, a, X, True)
    packed = tuple_lean(w for pair in zip(left, right) for w in pair)
    return tuple_lean([a, packed, tuple_lean(lower), tuple_lean(upper)])


def witness(c):
    f, b = prefix(c)
    F, B = prefix(None if c == 11 else c)
    coeff = tuple_lean(map(pack, [f, F, b, B]))
    a, r, h, d = box(c)
    R = r*OUTER
    # In the order of the fields of Box. Box.tables checks the coordinates,
    # the rounding directions and the results for every one of these rows.
    points = [
        (a, h), (r, h), (a, d), (R, d), (R*GROW, d), (a*OUTER*EPS, h),
        (a*EPS, h, 10000), (a*EPS, h, 100), (R*EPS, d), (R, d, 10000),
        (R*GROW, d, 10000), (R*EPS, d, 10000),
    ]
    coords = [*map(real, (a, r, h, d)), *exponential(h), *exponential(d)]
    samples = ",\n  ".join(sample(c, *pt) for pt in points)
    if c == 11:
        params, m = " {m : ℕ} (hm : 11 ≤ m)", "m"
        inputs = "wide_prefix hm (by decide +kernel) (by decide +kernel)"
    else:
        params, m = "", str(c)
        inputs = f"finite_prefix rows{c} (by decide) (by decide) (by decide +kernel)"
    return f"""import BoxProof

namespace KimPark.Sharp.Cert.Case{c}
open KPWide
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option linter.style.longLine false

def data : Coeffs := {coeff}
def rect : Box := ⟨{','.join(map(str, coords))},
  {samples}⟩

theorem proof{params} : ∃ a b c d : ℝ, FiniteTests {m} a b c d := by
  have pr : PrefixOK {m} {c} data := by
    unfold data
    exact {inputs}
  exact ⟨_,_,_,_,(rect.sound pr (by decide +kernel) (by decide +kernel)).tests⟩

end KimPark.Sharp.Cert.Case{c}
"""
