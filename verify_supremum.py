"""Exact checks for the sharp upper bound. Run with Python 3.10+."""
from fractions import Fraction as Q
from concurrent.futures import ProcessPoolExecutor
import verify_trees as v

N = 1450


def require(ok):
    if not ok:
        raise ArithmeticError("failed supremum certificate")


def palette(m):
    v.N = N
    f, b = v.series_by_groups(m)
    require(all(1000*x < 2321*y for x,y in zip(b,f)))
    if m == 11:
        return f
    if m is None:
        return b


def exp_bounds(x):
    # Taylor through degree 22, successive tail ratios below 1/2.
    require(0 <= x <= 2)
    s = t = Q(1)
    for k in range(1,23):
        t = t*x/k
        s += t
    return s, s+2*t*x/23


def cycles(q, seq):
    # Terms of orders 1..60, repetitions 2..40. Both omitted tails
    # (including the logarithmic derivative) cost less than 10^-14.
    val = dot = Q(0)
    for n,c in enumerate(seq[:60],1):
        p = q**n
        t = c*p
        # Round downward to a grid to keep denominators small.
        for k in range(2,41):
            t *= p
            val += Q((t*10**23)//k,10**23)
            dot += Q((n*t*10**23)//1,10**23)
    return val,dot


def analytic():
    v.N=60
    f,b = v.checked_series(None)
    f3,b3 = v.checked_series(3)
    eps=Q(1,10**14)
    q=Q('.248')
    a=8*q*q
    tail=a**61*(61-60*a)/(1-a)**2/(1-q)+8*q**41/(1-8*q**41)**2/(1-q)
    require(tail+2400*Q(1,10**23)<eps)
    u,du=cycles(q,b)
    s,ds=cycles(q,f[1:])
    require(u+eps<Q('.040') and du+eps<Q('.093'))
    require(s+eps<Q('.042') and ds+eps<Q('.103'))
    q=Q('.243')
    require(cycles(q,b3)[0]>Q('.0375'))
    for k,bound in [(2,'1.0672'),(3,'1.0147')]:
        require(sum(c*q**(k*i) for i,c in enumerate(f3))>Q(bound))
    def g(y):
        x,X=exp_bounds(Q(y))
        return (Q('.0375')+q*(x**3+3*Q('1.0672')*x+2*Q('1.0147'))/6-Q(y),
                q*(x**3+Q('1.0672')*x)/2-1,q*(X**3+Q('1.0672')*X)/2-1)
    require(g('.611')[2]<0<g('.612')[1] and g('.612')[2]<Q('.002'))
    require(g('.612')[0]>Q('.0007'))
    lo,hi=Q('.23868564645'),Q('.23868564646')
    l,h=Q('.59023745427'),Q('.59023745430')
    # At q, bracket E(q) solving E - exp(-E) = U(q).  The function
    # q exp(E(q)) exp(exp(E(q)) - 1 + S(q)) increases through 1.
    for q, left, right in [(lo, l, Q('.590237454281')),
                           (hi, Q('.590237454283'), h)]:
        u = cycles(q, b)[0]
        s = cycles(q, f[1:])[0]
        x = exp_bounds(left)[0]
        X = exp_bounds(right)[1]
        require(left - 1/exp_bounds(left)[1] < u)
        require(right - 1/exp_bounds(right)[0] > u + eps)
        if q == lo:
            require(q * X * exp_bounds(X - 1 + s + eps)[1] < 1)
        else:
            require(q * x * exp_bounds(x - 1 + s)[0] > 1)
    require(Q('2.3218642644')<1/(hi*exp_bounds(h)[1]))
    require(1/(lo*exp_bounds(l)[0])<Q('2.3218642648'))
    require(3*10**3*N**2*39 < 2*Q('1.018')**N)
    print("Critical-point brackets, cycle bounds and contour cutoff verified.",flush=True)


if __name__ == '__main__':
    analytic()
    with ProcessPoolExecutor(max_workers=5) as pool:
        *_,f11,b_inf=pool.map(palette,[*range(3,12),None])
    require(all(1000*x<2321*y for x,y in zip(b_inf,f11)))
    print("All palettes certified for tree orders 1 through",N+1)
