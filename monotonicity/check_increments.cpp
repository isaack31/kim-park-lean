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
constexpr unsigned paper_limit = 2200;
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
    for (unsigned j=n; j<sigma.size(); j+=n) sigma[j] += term;
    for (unsigned i=1; i<=n; ++i) addmul(out[n],sigma[i],out[n-i]);
    divide(out[n],n);
}

struct Counts {
    Row f, b; // b[n] = t[n+1]
    // Palette zero denotes the unrestricted recurrence.
    explicit Counts(unsigned m, unsigned limit = paper_limit) : f(limit+1), b(limit+1) {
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
    for (unsigned n=2; n<lo.f.size(); ++n) {
        const Z low=lo.b[n]*lo.f[n-1]-hi.b[n-1]*hi.f[n];
        const Z high=hi.b[n]*hi.f[n-1]-lo.b[n-1]*lo.f[n];
        // low and high must use a consistent denominator for each mixed difference.
        const Z left = 42*n*n*low - 25*hi.f[n]*lo.f[n-1];
        const Z right = 480*lo.f[n]*hi.f[n-1] - 133*n*n*high;
        if (left < 0 || right < 0 || (left == 0) != (m == 4 && n == 5)
            || (right == 0) != (m == 4 && n == 6))
            throw std::logic_error("sharp increment at m="+std::to_string(m)+", n="+std::to_string(n));
    }
    std::cout << m << " verified through " << lo.f.size()-1 << std::endl;
}

// Keep the optional coefficient export for independent comparisons.
// Lean generates its own candidates and does not read this output.
int main(int argc, char **argv) {
    if (argc == 3 && std::string(argv[1]) == "--rows") {
        const std::string arg = argv[2];
        unsigned m = 0;
        while (m <= cap && std::to_string(m) != arg) ++m;
        if (m > cap || m == 1 || m == 2) throw std::invalid_argument("palette");
        const Counts data(m, 2300);
        for (size_t i = 0; i < data.f.size(); ++i)
            std::cout << data.f[i] << ' ' << data.b[i] << '\n';
        return 0;
    }
    if (argc != 1) throw std::invalid_argument("expected no arguments or --rows m");
    const Counts unbounded(0);
    const Counts threshold(cap);
    check(threshold,unbounded,cap);
    for (unsigned m=3; m<cap; ++m) {
        const Counts exact(m);
        check(exact,exact,m);
    }
}
