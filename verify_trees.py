"""Kim and Park, Conjecture 4.2, arXiv:2612.15972v1.

Exact finite part of the proof. Only the Python 3 standard library is needed.
Arrays are indexed by forest order.
"""

from fractions import Fraction
from pathlib import Path
import re

N = 89


def exact(a, n):
    q, r = divmod(a, n)
    if r:
        raise ArithmeticError((a, n))
    return q


def multiset_term(weights, terms, n):
    """[z^n] MSET(W), with coefficients w_j given for 1 <= j <= n."""
    return exact(sum(j * weights[j] * terms[n - k]
                     for j in range(1, n + 1)
                     for k in range(j, n + 1, j)), n)


def series(m):
    """Return F and B_m. Use m=None for the unrestricted model."""
    f = [1] + [0] * N
    t = [0] * (N + 1)
    if m is None:
        b = [1] + [0] * N
    else:
        u = [[1] + [0] * N for _ in range(m + 1)]
        b = u[m]
    for n in range(1, N + 1):
        t[n] = b[n - 1]
        f[n] = multiset_term(t, f, n)
        if m is None:
            b[n] = multiset_term(f, b, n)
        else:
            for j in range(1, m + 1):
                u[j][n] = exact(sum(
                    i * f[i] * u[j - k][n - i*k]
                    for k in range(1, min(n, j) + 1)
                    for i in range(1, n // k + 1)), n)
    return f, b


def series_by_groups(m):
    """Second calculation using Newton identities in the number of groups."""
    forest, product = [1], [1]
    sigma, tau = [0] * (N + 1), [0] * (N + 1)
    if m is not None:
        groups = [[1] for _ in range(m + 1)]
    for n in range(1, N + 1):
        for j in range(n, N + 1, n):
            sigma[j] += n * product[n-1]
        forest.append(exact(sum(sigma[i] * forest[n-i] for i in range(1, n+1)), n))
        if m is None:
            for j in range(n, N + 1, n):
                tau[j] += n * forest[n]
            product.append(exact(sum(tau[i] * product[n-i] for i in range(1, n+1)), n))
        else:
            groups[0].append(0)
            for s in range(1, m + 1):
                groups[s].append(exact(sum(
                    forest[i] * groups[s-k][n-i*k]
                    for k in range(1, s + 1)
                    for i in range(n // k + 1)), s))
            product.append(groups[m][-1])
    return forest, product


def checked_series(m):
    values = series(m)
    if values != series_by_groups(m):
        raise ArithmeticError(f"The two recurrences disagree for m = {m}")
    return values


def check_witnesses(values):
    """Compare every untrusted input digit to both independent recurrences."""
    lean = (Path(__file__).parent / "Conjectures" / "KPFinite.lean").read_text()
    if f"def N : Nat := {N}\n" not in lean:
        raise ArithmeticError("Inconsistent certificate length")
    rows = dict(re.findall(r"def (\w+) : Nat := kpDigits!\[([\d,\s]+)\]", lean))
    expected = {"fInf": values[None][0], "bInf": values[None][1],
                **{f"f{m}": values[m][0] for m in (3, 4, 5)}}
    if set(expected) != set(rows):
        raise ArithmeticError("Inconsistent set of certificates")
    for name, row in expected.items():
        if [int(digit) for digit in rows[name].split(",")] != row:
            raise ArithmeticError(f"Incorrect Lean coefficient in {name}")
    print(f"{len(rows) * (N+1)} coefficients supplied to Lean verified.")


def check():
    values = {m: checked_series(m) for m in (None, 3, 4, 5)}
    check_witnesses(values)
    f_inf = values[None][0]
    f3, b3 = values[3]
    if (b3[10], 2*f3[10], b3[11], f3[11]) != (34395, 34400, 123998, 61403):
        raise ArithmeticError("Incorrect three-colour witness")
    best = Fraction(b3[11], f3[11])
    if not 2 < best < Fraction(101, 50):
        raise ArithmeticError("Claimed minimum outside the required interval")
    print(f"m=3, n=12 | minimum = {best}")
    for m in (3, 4, 5):
        f, b = values[m]
        bound = f_inf if m == 5 else f
        start = 12 if m == 3 else 11
        gap, index = min((50*b[j] - 101*bound[j], j) for j in range(start, N+1))
        if gap <= 0:
            raise ArithmeticError((m, index, gap))
        print(f"m{'>=' if m == 5 else '='}{m} | minimum of 50B - 101F = {gap} "
              f"at tree order {index+1}")
    print(f"Exact check complete for tree orders 12 through {N+1}.")


if __name__ == "__main__":
    check()
