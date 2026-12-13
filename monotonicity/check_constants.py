"""Small rational checks for the paper. Python 3.10+ and the standard library."""
from fractions import Fraction as Q
from pathlib import Path
import sys

# In the arXiv archive both helper modules are adjacent to this file.
# In the source repository they are at the root.
here = Path(__file__).resolve().parent
if not (here / 'verify_trees.py').is_file():
    sys.path.insert(0, str(here.parent))
import verify_trees as counts
from verify_supremum import analytic, exp_bounds


def check(ok, claim):
    if not ok:
        raise ArithmeticError(claim)


def table():
    counts.N = 12
    expected = [
        (3, 11, 34395, 17200, -17450),
        (3, 12, 123998, 61403, -1803),
        (3, 13, 452206, 222032, 185068),
        (4, 12, 138715, 67052, 163498),
        (5, 12, 142417, 68428, 209622),
        (None, 12, 143609, 68856, 225994),
    ]
    rows = {m: counts.checked_series(m) for m in (3, 4, 5, None)}
    for m, n, trees, forests, margin in expected:
        f, b = rows[m]
        check((b[n-1], f[n-1]) == (trees, forests), (m, n))
        check(50*trees-101*forests == margin, ('margin', m, n))
    check(50*rows[5][1][11] - 101*rows[None][0][11] == 166394, 'mixed lower')
    print('All six table rows and the mixed lower bound verified.')


def constants():
    def lower(x):
        return exp_bounds(Q(x))[0]

    def upper(x):
        return exp_bounds(Q(x))[1]

    # Critical point and uniform estimates.
    x = Q('.238')
    y = Q('.622')
    X = Q('1.863')
    d = Q('.018')
    a = 1+d
    check(x*lower(y)*(lower(2*y)+1+x*x)/2 > 1, 'height derivative')
    check(upper(y) < X and lower('.59') > Q('1.8'), 'height')
    check(2*Q('.243')*X < 1 and a*Q('.243') < Q('.248'), 'radius')
    check(y-x*x/2 < Q('.594') and Q('.59023745427')-Q('.04') > Q('.55'), 'tau')
    check(Q('1.103')*upper(Q('.103')*d) < Q('1.11'), 'slope')
    check(1+Q('1.11')*d < Q('1.021'), 'slope range')
    check(Q('.093') + Q('1.103')*Q('1.021')*Q('.594') < Q('.77'), 'radial growth')
    check(1+(2+X)*X/(1+X) < Q('3.53'), 'third derivative')
    check(1+(6+6*X+X*X)*X/(1+X) < 16, 'fourth derivative')
    t = 1/upper('.65') - 1
    check(1+t+t*t/2+t**3/6 > Q('.61'), 'cubic')
    check(upper('.042')*Q('1.103')-1 < Q('.151'), 'cycle remainder')
    check(Q('.093')/Q('.248')+Q('.151') < Q('.61'), 'bottom')
    check(a*Q('.594') < Q('.61'), 'leading term')
    check(y+Q('.77')*d < Q('.636'), 'modulus')
    check((y+Q('.77')*d)**2-y*y < d < Q('.135')**2, 'right edge')
    z = Q('.7')
    cos_lo = 1-z*z/2
    cos_hi = cos_lo+z**4/24
    check(x*(1-cos_hi)/3 > Q('.77')*d, 'angle')
    check(x*Q('2.12')*cos_lo-Q('.135')*Q('1.02')-Q('.093')-Q('.151')*Q('.61') > 0,
          'angular derivative')
    check(1/upper('.042')-16*d/12 > Q('.93'), 'quartic')
    check(Q('.77')*Q('3.53') < 3*Q('.93'), 'wall')
    check(lower(Q('.59')-Q('1.11')*d) > Q('1.76'), 'cut height')
    check(upper(X-1+Q('.042')) < Q('2.5') and 1+Q('1.76')**2/Q('2.5') > Q('2.2'),
          'second derivative lower')
    check((1+X)*Q('1.021') < 3, 'second derivative upper')
    check(Q('1.11')/Q('2.2') < Q('.51'), 'height deficit')
    check(Q('.55')-Q('1.11')*Q('.51')*d > Q('.53'), 'mass deficit')
    check((y+Q('.77')*d)**2-(y-Q('.51')*d)**2 < Q('.03'), 'imaginary part')
    check(Q('1.06')/3 > Q('.59')**2 and Q('1.54')/(Q('.96')*Q('2.2')) < Q('.86')**2,
          'weight enclosure')
    check(1-a*(Q('.51')+Q('.8')/6) > Q('.34'), 'jump enclosure')
    check(Q('2.33')*Q('.248')*upper('.636')+Q('.636')+Q('.04') < 3, 'circle')
    # The normalized variance increases, and the relative error decreases.
    n = 2200
    check(Q(3, 2)*(1-Q(1, 2*n))/((1+Q(1,n))**2*(1+Q(2,n))) >= Q('1.49'), 'variance')
    check(10**5*n**3*47 < a**n and n < 47**2 and (1+Q(1,n))**7 < a*a, 'cutoff')
    check(Q('.2006')*Q('1.49')-Q('.0731')*Q('3.75') > Q('.024'), 'covariance')
    check(Q('.59')*Q('.024') > Q('.014') and Q('.86')**2*Q('1.02')*Q('3.75') < Q('2.83'),
          'determinant')
    mu, eps = Q(3,2*(n+1)), Q(1,5000*n*n)
    check(Q('.59')*(1-mu)-2*eps > Q('.58') and Q('.86')*(1+Q('1.02')*mu)+2*eps < 1,
          'denominators')
    check(Q('2.33')*Q('2.831') < 20*Q('.58')**2 and 2*Q('.013') > Q('.01'), 'increment')
    print('Slit estimates, two moments, cutoff and determinant bounds verified.')


if __name__ == '__main__':
    analytic()
    table()
    constants()
