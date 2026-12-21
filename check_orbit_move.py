"""Finite Whittaker transport in Q(sqrt(2)). Inert primes and exact trace phases."""
from fractions import Fraction
from functools import lru_cache
from math import gcd
import mpmath as mp

mp.mp.dps = 158
one, eps = (1, 0), (3, 2)
rt = mp.sqrt(2)
lam = 3 + 2*rt
r = 1/lam
tau = 2*mp.pi*mp.j


def mul(x, y):
    a, b = x
    c, d = y
    return a*c+2*b*d, a*d+b*c


def norm(x):
    return x[0]**2-2*x[1]**2


def conj(x):
    return x[0], -x[1]


def minus_one(x):
    return x[0]-1, x[1]


@lru_cache(None)
def unit(j):
    if j < 0:
        return conj(unit(-j))
    if j == 0:
        return one
    a = unit(j//2)
    return mul(mul(a, a), eps if j % 2 else one)


def val(z, p):
    v = 0
    assert z
    while z % p == 0:
        v += 1
        z //= p
    return v


def valuation(x, p):
    return val(gcd(*x), p)


def fractional_p_part(f, p):
    m = p**val(f.denominator, p)
    return Fraction(f.numerator * pow(f.denominator//m, -1, m), m) % 1


def character(f):
    q = f % 1
    return mp.exp(tau*mp.mpf(q.numerator)/q.denominator)


def test(p, a, n, seed, off):
    # a(t) lower(q/d), q = eps^n - 1. q/d may have an intermediate denominator.
    d = p**a
    q = minus_one(unit(n))
    back = mul(q, unit(-n))
    h = max(0, a-valuation(q, p))
    den = p**max(0, 2*h-off)
    # t = seed/den. Unramified spherical Satake parameters 1,1, center trivial.
    def local(j, shift):
        z = mul(seed, unit(j))
        l = valuation(z, p)-val(den, p)
        b = a-valuation(shift, p)
        f = Fraction(0)
        if b > 0:
            l += 2*b
            f = -fractional_p_part(
                Fraction(2*mul(z, conj(shift))[0]*d, den*norm(shift)), p)
        size = Fraction(l+1, p**l) if l >= 0 else Fraction(0)
        return size, f % 1

    size, _ = local(0, q)
    assert size > 0
    # Normalize out the constant size. Compare all phases exactly in Q/Z.
    @lru_cache(None)
    def level(j):
        v, f = local(j, q)
        shift = Fraction(2*mul(seed, unit(j))[0]*d, den)
        assert v == size
        assert (v, (f-shift) % 1) == local(j+n, q) == local(j, back)
        return f

    direct = []
    def total(j):
        tr = Fraction(2*mul(mul(seed, unit(j)), conj(q))[0]*d, den*norm(q))
        return (level(j)+tr) % 1
    for j in range(n):
        z = total(j)
        assert total(j+n) == z
        direct.append(character(z))
    x = (seed[0]+rt*seed[1])*d/den
    y = (seed[0]-rt*seed[1])*d/den
    x, y = 2*mp.pi*x, -2*mp.pi*y
    m = 185
    # Use the two decaying embeddings and extend by the exact trace relation.
    um1 = {j: mp.expm1(mp.j*x*r**(-j)) for j in range(-m, 0)}
    vm1 = {j: mp.expm1(mp.j*y*r**j) for j in range(m+1)}
    def trace(j):
        return character(Fraction(2*mul(seed, unit(j))[0]*d, den))
    for j in range(-m, 0):
        vm1[j] = mp.conj(trace(j))*(1+um1[j])-1
    for j in range(m+1):
        um1[j] = trace(j)*(1+vm1[j])-1
    beta = {j: character(level(j)) for j in range(-m, m+1)}
    # Each period phase is also computed with the independent real formula.
    err = max(abs(direct[j]-beta[j]*mp.exp(mp.j*(x*r**(n-j) + y*r**j)/(1-r**n)))
              for j in range(n))
    assert err < mp.mpf('1e-142')
    residual = (mp.fsum(direct)-mp.fsum(beta[j] for j in range(n))
                -mp.fsum(beta[j+n]*um1[j] for j in range(-m, 0))
                -mp.fsum(beta[j]*vm1[j] for j in range(m+1)))
    adj = mp.fsum(character(local(j, back)[1])*um1[j]*vm1[j+n]
                  for j in range(-m, m-n+1))
    wrong = mp.fsum(beta[j]*um1[j]*vm1[j+n] for j in range(-m, m-n+1))
    B = abs(x*y)
    L = 2*(abs(x)+abs(y))*r/(1-r)
    rho = r**n
    bound = rho**2 * (((2*n+1)*B + L)/(1-rho) + n*B*rho/(1-rho)**2)
    assert abs(residual-adj) < bound + mp.mpf('1e-129')
    return err, abs(residual-adj)/bound, abs(residual-wrong)/bound, h


def main():
    print('Q(sqrt(2)), inert p, unramified spherical Satake (1,1), 158 digits')
    count = 0
    for p in [3, 5, 11, 13]:
        assert pow(2, (p-1)//2, p) == p-1
        experiments = [(a, test(p, a, n, seed, off)) for a in (1, 2, 3)
                       for n in (2, 4, 6, 12, 14, 19, 24, 33, 36, 55, 68)
                       for seed, off in [((1, 0), 0), ((2, -1), 1)]]
        partial = [t for a, t in experiments if 0 < t[-1] < a]
        assert partial
        err, ratio, neg, _ = map(max, zip(*(t for a, t in experiments)))
        assert neg > mp.mpf('1e25')
        count += len(experiments)
        print('p=%2d  %d cases  %2d partial  max errors %s  error/bound %s  wrong/bound %s'
              % (p, len(experiments), len(partial), mp.nstr(err, 4),
                 mp.nstr(ratio, 5), mp.nstr(neg, 4)))
    print(count, 'cases passed. Transport uses exact local trace arithmetic.')
    print('Comparing the real adjacent sums uses numerical estimates.')


if __name__ == '__main__':
    main()
