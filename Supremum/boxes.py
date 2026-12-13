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


def samples(c):
    a, b, h, d = box(c)
    A, B = real(a), real(b)
    R = b*OUTER
    T = f"({B}*1.018)"
    return {
        "ac": (a, A, h, 1),
        "bc": (b, B, h, 1),
        "ad": (a, A, d, 1),
        "out": (R, T, d, 1),
        "big": (R*GROW, f"({T}*grow)", d, 1),
        "sqr": (a*OUTER*EPS, f"({A}*1.018*eps)", h, 1),
        "u": (a*EPS, f"({A}*eps)", h, 10000),
        "v": (a*EPS, f"({A}*eps)", h, 100),
        "small": (R*EPS, f"({T}*eps)", d, 1),
        "off": (R, T, d, 10000),
        "far": (R*GROW, f"({T}*grow)", d, 10000),
        "near": (R*EPS, f"({T}*eps)", d, 10000),
    }

def heading(c):
    f, b = prefix(c)
    F, B = prefix(None if c == 11 else c)
    coeff = tuple_lean([pack(f), pack(F), pack(b), pack(B)])
    text = f"""import BoxBridge

namespace KimPark.Sharp.Cert.Case{c}
open Real KPWide
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

private lemma small_div (x : ℝ) : x / 0.0001 = 10000*x := by
  rw [show (0.0001:ℝ) = 1/10000 by norm_num]; ring

private lemma big_div (x : ℝ) : x / 1.01 = 100*x/101 := by
  rw [show (1.01:ℝ) = 101/100 by norm_num]; ring

def data : Coeffs := {coeff}
"""
    if c == 11:
        text += """
theorem inputs {m : ℕ} (hm : 11 ≤ m) : PrefixOK m 11 data := by
  unfold data
  exact wide_prefix hm (by decide +kernel) (by decide +kernel)
"""
    else:
        text += f"""
theorem inputs : PrefixOK {c} {c} data := by
  unfold data
  exact finite_prefix rows{c} (by decide) (by decide) (by decide +kernel)
"""
    for name, y in zip(["c", "d"], box(c)[2:]):
        x, X = exponential(y)
        text += f"""
theorem exp_{name} : Range (exp {real(y)}) {x} {X} ∧ exp {real(y)} ≤ 2 := by
  have b := abs_le.mp (Real.exp_bound (x := {real(y)}) (by norm_num) (n := 16) (by decide))
  norm_num [Finset.sum_range_succ, Nat.factorial] at b
  refine ⟨⟨?_,?_⟩,?_⟩ <;> norm_num [D] <;> linarith [b.1,b.2]
"""
    return text


def theorem(c, name, args):
    radius, rad, y, k = args
    a = coord(radius)
    exp_name = "exp_c" if y == box(c)[2] else "exp_d"
    x, X = exponential(y)
    if k == 1:
        height = real(y)
        decl = f"  have e := {exp_name}"
    else:
        x, X = x//k, X//k+1
        u = "eps" if k == 10000 else "0.01"
        height = f"({real(y)}+log {u})"
        decl = f"""  have e := shifted_exp (k := {k}) (x := {height}) (v := {u}) {exp_name}.1
    (by norm_num [eps]) (by norm_num [eps]) {exp_name}.2 rfl (by norm_num [eps]) (by decide)"""
    left, lower = table(c, a, x, False)
    right, upper = table(c, a, X, True)
    packed = tuple_lean([w for pair in zip(left, right) for w in pair])
    params = " {m : ℕ} (hm : 11 ≤ m)" if c == 11 else ""
    m = "m" if c == 11 else c
    inputs = "(inputs hm)" if c == 11 else "inputs"
    return f"""
def t_{name} : Table := {packed}
theorem at_{name}{params} :
    Covers {m} {rad} {height} {tuple_lean(lower)} {tuple_lean(upper)} := by
{decl}
  exact evaluate {a} t_{name} {inputs} (by norm_num [D,eps,grow])
    (by norm_num [eps,grow]) e.1 e.2 (by decide +kernel)
"""


# Entries name exactly the one-sided comparisons used by each field
# of PointTests, in order from left through frontHi.
FIELDS = [
    "ac0u", "bc0l bc1l", "bc1u", "ad1l", "out0u", "out1u",
    "ac2l", "out2u", "out3u ac2l", "out4u ac2l",
    "big0u out0l", "big1u out1l", "sqr2l out2u",
    "v0l u0u ac0u",
    "u0l u0u v0l ac0u far0u off0l near0l out0u big0u out0l small0l",
    "u0l u0u v0l ac0u far0u off0l near0l out0u big0u out0l small0l",
]


def finish(c):
    coords = " ".join(map(real, box(c)))
    params = " {m : ℕ} (hm : 11 ≤ m)" if c == 11 else ""
    m = "m" if c == 11 else c
    text = f"""
theorem proof{params} : PointTests {m} {coords} := by
  constructor
"""
    text += "  · norm_num\n"*6
    for field in FIELDS:
        proofs = []
        for term in field.split():
            name, k = term[:-2], term[-2]
            side = "lower" if term[-1] == "l" else "upper"
            source = f"(at_{name} hm)" if c == 11 else f"at_{name}"
            proofs.append(f"have h{len(proofs)} := {source}.m{k}.{side}")
        names = [f"h{i}" for i in range(len(proofs))]
        text += "  · " + "\n    ".join(proofs) + "\n"
        text += """    simp only [sec,probe,margin,base0,base2,cost,Real.log_one,add_zero,
      mul_one,div_one,eps,grow,small_div,big_div,D,Vec.v0,Vec.v1,Vec.v2,Vec.v3,Vec.v4,
      Nat.cast_ofNat,Nat.cast_pow] at """ + " ".join(names) + " ⊢\n"
        text += "    linarith only [" + ",".join(names) + "]\n"
    return text


def witness(c):
    text = heading(c)
    for name, args in samples(c).items():
        text += theorem(c, name, args)
    return text + finish(c) + f"\nend KimPark.Sharp.Cert.Case{c}\n"
