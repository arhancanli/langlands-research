"""Control the two Mellin indices using the spherical lower translate at inert primes.
Uses mpmath. Truncations at regular points are diagnostics, not a continuation proof."""
from functools import lru_cache
from fractions import Fraction
from importlib.util import spec_from_file_location, module_from_spec
from pathlib import Path
import mpmath as m

spec = spec_from_file_location("move", Path(__file__).with_name("check_orbit_move.py"))
a = module_from_spec(spec)
spec.loader.exec_module(a)

m.mp.dps = 64
z = m.mpc('-6.25', '0.72')
ell = m.log(a.lam)
tau = 2*m.pi*m.j


def value(t, l, p):
    """t=seed/p^2 lower(l/p). W at the spherical vector."""
    if l[0] % p == l[1] % p == 0:
        return m.mpc(0)
    arg = Fraction(-2*a.mul(t, a.conj(l))[0], p*a.norm(l))
    return a.character(a.fractional_p_part(arg, p))


def time(x, i, P):
    # Periodic progression j=i mod P, regularized exactly for j<0 then truncated.
    X = tau*x*a.lam**i
    pos = m.fsum(m.exp(P*j*ell*z)*m.expm1(X*a.lam**(P*j))
                 for j in range(10))
    neg = m.fsum(X**j/(m.factorial(j)*m.expm1(P*(z+j)*ell))
                 for j in range(1, 160))
    return a.lam**(z*i)*(pos+neg)


@lru_cache(None)
def g(xi, k, P):
    t = z+tau*k/(P*ell)
    return m.gamma(t)*m.exp(t*(-m.log(2*m.pi)+xi*tau/4))


def gammas(x, P, lim):
    u = m.log(abs(x))
    v = int(m.sign(x))
    return [m.fsum(g(v, k, P)*m.exp(-tau*k*u/(P*ell))
                   for k in range(i-lim*P, i+lim*P, P)) for i in range(P)]


def test(seed, p, P):
    assert a.valuation(a.minus_one(a.unit(P)), p) > 0
    I = range(P)
    roots = [a.character(Fraction(-i, P)) for i in I]
    x, y = (seed[0]+a.rt*seed[1])/p, -(seed[0]-a.rt*seed[1])/p
    # Sample directly, without the centered product, using U'_n and a(eps^i).
    left, right = [time(x, i, P) for i in I], [time(y, i, P) for i in I]
    total = 0
    for i in I:
        for j in I:
            n = (-i-j) % P
            back = tuple(-x for x in a.minus_one(a.unit(-n)))
            total += value(a.mul(seed, a.unit(i)), back, p)*left[i]*right[j]
    # Construct the two finite sums M_k M_l^*, including the two different signs.
    A = {}
    for r in I:
        for h in I:
            diff = tuple(x-y for x, y in zip(a.unit(r), a.unit(h)))
            A[r, h] = value(seed, diff, p)
    T = {(k,l): m.fsum(roots[(-k*r+l*h) % P]*A[r,h] for r in I for h in I)/P**2
         for k in I for l in I}
    assert abs(m.fsum(T[k,k] for k in I)) < m.mpf('1e-53')  # W(seed/p²)=0.
    def transform(lim, wrong):
        L, H = gammas(x, P, lim), gammas(y, P, lim)
        return abs(x*y)**(-z)*m.fsum(T[k,(-l if wrong else l) % P]*L[k]*H[l]
                                     for k in I for l in I)/ell**2
    err = lambda x: abs(total-x)/max(1,abs(total))
    a0, a1, bad = err(transform(22, False)), err(transform(125, False)), err(transform(125, True))
    assert a1 < m.mpf('3e-11'), (p, seed, a1)
    return a0, a1, bad


if __name__ == '__main__':
    assert __debug__
    print("Finite lower translations, both signs of the real embeddings, z =", z)
    for p,P in [(3,4), (5,6), (11,12)]:
        checks = [test(seed, p, P) for seed in [(1,0), (0,1), (-2,1), (1,-1)]]
        short, full, wrong = map(max,zip(*checks))
        print("p =", p, "P =", P, "relative errors, short", m.nstr(short,5),
              "long", m.nstr(full,5), "wrong sign", m.nstr(wrong,5))
        assert full < short and wrong > m.mpf('1e-7')
    print("12 regularized sample controls passed. No theorem follows from truncation.")
