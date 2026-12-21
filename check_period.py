"""Independent numerical controls for Section 6 of claims/period.tex.

Uses mpmath. No analytic continuation in the arithmetic variable is inferred.
Controls use a finite list of coefficients in the four real sign quadrants.
"""
from functools import lru_cache
from itertools import product
import mpmath as mp

mp.mp.dps = 90
E = mp.exp
I = mp.j
pi = mp.pi
sqrt2 = mp.sqrt(2)
lam = 99+70*sqrt2  # (3+2 sqrt(2))^3, equal to one modulo 3+sqrt(2).
ell = mp.log(lam)
omega = 2*pi/ell
d1 = mp.mpf(1), mp.mpf(1)
d2 = 3+sqrt2, 3-sqrt2
nums = d1, d2
signs = (-1, 1)
quadrants = list(product(signs, repeat=2))
points = [(3, 1), (-4, 1), (1, 1), (-1, -1), (7, -4), (1, -2)]
coeff = [mp.mpc(i+1, 2-i) / (abs(a*a-2*b*b)**mp.mpc("1.4", "0.3"))
         for i, (a, b) in enumerate(points)]


def embed(d):
    for c, (a, b) in zip(coeff, points):
        x, y = (a+b*sqrt2)*d[0], (a-b*sqrt2)*d[1]
        yield c, abs(x), abs(y), int(mp.sign(x)), int(mp.sign(y))


@lru_cache(None)
def freq(d, s, t, k, l):
    return mp.fsum(c * E(-I*omega*(k*mp.log(x)+l*mp.log(y)))
                   for c, x, y, u, v in embed(d) if (s, t) == (u, v))


@lru_cache(None)
def gamma_side(sign, r):
    z = I*r*omega
    return E(-z*mp.log(2*pi)+I*sign*pi*z/2) * mp.gamma(z)


def g_residual(sign, X, m):
    """The regular part after deleting the diagonal gamma at z=-m.

    Compute from the positive samples and the exact Taylor continuation
    of the negative samples. Divide by the gamma residue at -m.
    """
    X = E(mp.log(X) % ell - ell)
    u = 2*pi*I*sign
    at_m = (u*X)**m/mp.factorial(m)
    positive = mp.fsum(mp.expm1(u*X*lam**j) * lam**(-m*j) for j in range(15))
    negative = mp.fsum((u*X)**j / (mp.factorial(j)*mp.expm1((j-m)*ell))
                       for j in range(1, 170) if j != m)
    fp = ell*(positive+negative-at_m/2)/at_m + mp.log(X)
    return fp - (mp.digamma(m+1)-mp.log(2*pi)+I*sign*pi/2)


def direct(d, eta, m, k):
    """Residue computed by expanding the product of the two real sample sums."""
    return mp.fsum(c*(s*t)**m * E(-I*omega*k*mp.log(x*y))
                   * (g_residual(eta*s, x, m)+g_residual(-eta*t, y, m))
                   for c, x, y, s, t in embed(d))


def pm(y, m):
    return mp.exp(mp.loggamma(m+1)+mp.loggamma(1-I*y)-mp.loggamma(m+1-I*y))


def spectral(d, eta, m, k, cutoff):
    """Gamma residues evaluated after separating the two ways to hit the pole."""
    total = 0
    for c, x, y, s, t in embed(d):
        tail = 0
        for r in range(1, cutoff+1):
            h = pmcache(r, m)
            xphase = E(-I*omega*r*mp.log(x))
            yphase = E(-I*omega*r*mp.log(y))
            tail += h*(gamma_side(-eta*t, r)*yphase + gamma_side(eta*s, r)*xphase)
            tail += mp.conj(h)*(gamma_side(-eta*t, -r)*mp.conj(yphase)
                                + gamma_side(eta*s, -r)*mp.conj(xphase))
        total += c * (s*t)**m * E(-I*omega*k*mp.log(x*y)) * tail
    return total


@lru_cache(None)
def pmcache(r, m):
    return pm(r*omega, m)


def residue_check():
    errors = []
    wrong = []
    for m, k in [(9, 0), (10, 2), (13, -3)]:
        for d, eta in product(nums, signs):
            v = direct(d, eta, m, k)
            computed = spectral(d, eta, m, k, 550)
            errors.append(abs(v-computed))
            wrong.append(abs(v-direct(d, -eta, m, k)))
    print("Direct sample regular parts vs two gamma rows:", len(errors),
          "max abs error", mp.nstr(max(errors), 6))
    print("Incorrect phase min abs discrepancy", mp.nstr(min(wrong), 6))
    assert max(errors) < mp.mpf("1e-14") and min(wrong) > mp.mpf("1e-3")


def extract(k):
    # Rounding exp(x) to each parity approximates fixed log phases.
    R, L = 5, 17
    ms = {(p, j): int(2*mp.floor(mp.exp(ell*(13+mp.mpf(j)/L))/2))+p
          for p in [0, 1] for j in range(L)}
    rows = {(d, e, p, j): spectral(d, e, ms[p, j], k, R)
            for d, e, p, j in product(nums, signs, [0, 1], range(L))}
    errors = []
    wrong = []
    for r in range(-R, R+1):
        if r == 0:
            continue
        gamma = mp.gamma(1-I*omega*r)
        def ordinate(d, e, p):
            return mp.fsum(rows[d, e, p, j]*mp.exp(-2*pi*I*j*r/L)
                           for j in range(L)) / (L*gamma)
        ys = {(d, e, p): ordinate(d, e, p) for d, e, p in product(nums, signs, [0, 1])}
        A, B = gamma_side(-1, r), gamma_side(1, r)
        mixed = {}
        for d, delta in product(nums, signs):
            u, v = ((ys[d, eta, 0]+delta*ys[d, eta, 1])/2 for eta in (1, -1))
            mixed[d, delta, 1] = (A*u-B*v)/(A*A-B*B)
            mixed[d, -delta, -1] = (A*v-B*u)/(A*A-B*B)
        f = E(-I*omega*(k*mp.log(d2[0])+(k+r)*mp.log(d2[1])))
        g = E(-I*omega*((k+r)*mp.log(d2[0])+k*mp.log(d2[1])))
        for s, t in quadrants:
            a, b = mixed[d1, s, t], mixed[d2, s, t]
            row, col = (b-g*a)/(f-g), (b-f*a)/(g-f)
            errors.extend([abs(row-freq(d1, s, t, k, k+r)),
                           abs(col-freq(d1, -t, -s, k+r, k))])
            wrong.append(abs(col-freq(d1, s, t, k+r, k)))
    print("Finite band row", k, "entries:", len(errors), "max abs error", mp.nstr(max(errors), 6),
          "detectable index errors:", sum(x > mp.mpf("1e-5") for x in wrong))
    assert max(errors) < mp.mpf("1e-22") and max(wrong) > mp.mpf("0.1")


if __name__ == "__main__":
    residue_check()
    for k in (0, 2, -3):
        extract(k)
