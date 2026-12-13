// Exact finite certificate for the successive tree/forest ratios.
// g++ -O3 -std=c++17 check_increments.cpp -lgmpxx -lgmp -o check
#include <gmpxx.h>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <algorithm>
#include <string>

using Z = mpz_class;
using Row = std::vector<Z>;
constexpr unsigned limit = 2200;
constexpr unsigned cap = 18;

void addmul(Z& a, const Z& b, const Z& c) {
    mpz_addmul(a.get_mpz_t(), b.get_mpz_t(), c.get_mpz_t());
}
void divide(Z& z, unsigned d) {
    if (!mpz_divisible_ui_p(z.get_mpz_t(), d)) throw std::logic_error("inexact division");
    mpz_divexact_ui(z.get_mpz_t(), z.get_mpz_t(), d);
}

// Next coefficient of the multiset transform with atom counts atom[n].
// sigma[j] holds the divisor sum after processing atom sizes 1,...,n.
void multiset(Row& out, Row& sigma, unsigned n, const Z& count) {
    const Z term = n * count;
    for (unsigned j=n; j<=limit; j+=n) sigma[j] += term;
    for (unsigned i=1; i<=n; ++i) addmul(out[n],sigma[i],out[n-i]);
    divide(out[n],n);
}

struct Counts {
    Row f = Row(limit+1), b = Row(limit+1); // b[n] = t[n+1]
    explicit Counts(unsigned m) { // zero means unrestricted
        Row sigma(limit+1), tau(limit+1);
        std::vector<Row> g(m+1,Row(limit+1));
        f[0]=b[0]=g[0][0]=1;
        for (unsigned n=1; n<=limit; ++n) {
            multiset(f,sigma,n,b[n-1]);
            if (m==0) {
                multiset(b,tau,n,f[n]);
                continue;
            }
            // g[q] counts multisets of exactly q nonempty forests.
            g[1][n]=b[n]=f[n];
            for (unsigned q=2; q<=std::min(n,m); ++q) {
                Z& sum=g[q][n];
                if (n%q==0) sum=f[n/q]; // k=q
                for (unsigned k=1; k<q; ++k)
                    for (unsigned i=1, j=n-k; j>=q-k; ++i, j-=k) {
                        addmul(sum,f[i],g[q-k][j]);
                        if (j<k) break;
                    }
                divide(sum,q);
                b[n]+=sum;
            }
        }
    }
};

void check(const Counts& lo, const Counts& hi, unsigned m) {
    if (lo.b[0]!=1 || lo.b[1]!=1 || lo.f[0]!=1 || lo.f[1]!=1)
        throw std::logic_error("initial terms");
    for (unsigned n=2; n<=limit; ++n) {
        const Z low=lo.b[n]*lo.f[n-1]-hi.b[n-1]*hi.f[n];
        const Z high=hi.b[n]*hi.f[n-1]-lo.b[n-1]*lo.f[n];
        // low and high must use a consistent denominator for each mixed difference.
        if (100*n*n*low<=hi.f[n]*lo.f[n-1] || n*n*high>=20*lo.f[n]*hi.f[n-1])
            throw std::logic_error("increment at m="+std::to_string(m)+", n="+std::to_string(n));
    }
    std::cout << m << " verified through " << limit << std::endl;
}

int main() {
    const Counts unbounded(0);
    const Counts threshold(cap);
    check(threshold,unbounded,cap);
    for (unsigned m=3; m<cap; ++m) {
        const Counts exact(m);
        check(exact,exact,m);
    }
}
