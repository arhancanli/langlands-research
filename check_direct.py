"""Exact checks for central disintegration and simultaneous coordinates."""
from fractions import Fraction as F
from itertools import product
from math import gcd


def root(p, n):
    divisors = [d for d in range(1, n) if n % d == 0]
    for r in range(1, p):
        if pow(r, n, p) == 1 and all(pow(r, d, p) != 1 for d in divisors):
            return r
    raise ValueError("cyclic order unavailable")


def fourier():
    # For the discrete group of order n, take the lattice model dZ/nZ.
    # Every full character m restricts to m modulo n/d. Work in split
    # finite fields to compare Laurent sums without rounding.
    tests = wrong = fibers = 0
    for p in (31, 41, 61, 73, 97):
        for n in range(2, 27):
            if (p - 1) % n:
                continue
            z = root(p, n)

            def value(a, x):
                return pow(z, a * x % n, p)

            for d in range(1, n + 1):
                if n % d:
                    continue
                h = n // d
                f = [(j * j - 3 * j + 7) % p for j in range(n)]
                g = [(j ** 3 + j - 2) % p for j in range(n)]

                def coeff(v, m):
                    return sum(v[j] * value(-m, j) for j in range(n)) % p

                def restrict(v, a):
                    return [sum(v[j + k*d] * value(-a, k*d)
                                for k in range(h)) % p for j in range(d)]

                c = [coeff(f, m) * coeff(g, -m) % p for m in range(n)]
                for a in range(h):
                    lifts = list(range(a, n, h))
                    assert len(lifts) == d
                    fibers += 1
                    v = restrict(g, -a)
                    for shift in range(n):
                        u = restrict(f[shift:] + f[:shift], a)
                        actual = sum(r * s for r, s in zip(u, v)) % p
                        total = sum(c[m] * value(m, shift) for m in lifts) % p
                        expected = total * pow(d, -1, p) % p
                        assert actual == expected
                        wrong += int(total != actual)
                        tests += 1
    assert wrong
    print("Central Fourier pairs", tests, "fibres", fibers,
          "missing normalizations detected", wrong)


def mul(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in zip(*b))
                 for row in a)


def tr(a):
    return tuple(zip(*a))


def inv(a):
    (u, v), (w, z) = a
    d = u*z - v*w
    return ((F(z, d), F(-v, d)), (F(-w, d), F(u, d)))


def diag(x, y):
    return ((x, 0), (0, y))


def paired():
    # Rectangular arrays. The weights sum to zero. All insertions
    # must yield one common change of coordinates.
    tests = misses = 0
    for t, u in product(range(1, 16), repeat=2):
        a = ((1, 0, t), (0, 1, 1))
        b = mul(tr(a), diag(t, -t))
        j = ((1, t), (0, u))
        out = mul(inv(j), a)
        test = mul(b, j)
        assert mul(test, out) == mul(b, a)
        for m, n in ((1, -1), (0, 1), (-3, 4), (2, 2)):
            d = diag(m, n)
            op = mul(mul(inv(j), d), j)
            assert mul(test, mul(op, out)) == mul(b, mul(d, a))
            assert mul(j, mul(op, inv(j))) == d
            misses += int(mul(op, tr(op)) != mul(tr(op), op))
            tests += 1
    assert misses
    # A contracting angle between eigenlines can make the norm
    # arbitrarily large even when the eigenvalues are fixed.
    for t in range(1, 201):
        j = ((1, t), (0, 1))
        op = mul(inv(j), mul(diag(1, -1), j))
        assert mul(op, op) == diag(1, 1)
        assert op[0][1] ** 2 + op[1][1] ** 2 == 4*t*t + 1
    print("Simultaneous coordinate identities", tests,
          "non-normal examples", misses, "norm lower bounds", 200)


def collisions():
    # Approximate a circle k -> k^d and an additional isolated
    # atom over 1. Each grid point in the circle has weight 1/n.
    # The exact formula gives the mass ratio at the collision.
    cases = 0
    for d in range(1, 16):
        for n in range(1, 115):
            k = sum((j*d) % n == 0 for j in range(n))
            assert k == gcd(d, n)
            circle = F(k, n)
            atom = F(1, 1)
            assert circle / (circle + atom) <= F(d, n+d)
            assert atom / (circle + atom) >= F(n, n+d)
            cases += 1
    print("Atom and grid collisions", cases)


if __name__ == "__main__":
    fourier()
    paired()
    collisions()
