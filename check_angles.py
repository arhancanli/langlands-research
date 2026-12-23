"""Finite controls for Solvable induction in rank six. No numeric L-values."""

from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import gcd


def four_point_test():
    lines = ((1, 0), (0, 1), (1, 1), (1, 2))
    image = set()
    rows = Counter()
    count = 0
    for a, b, c, d in product(range(3), repeat=4):
        det = (a*d-b*c) % 3
        if not det:
            continue
        perm, trace = [], 0
        for i, (x, y) in enumerate(lines):
            u, v = (a*x+b*y) % 3, (c*x+d*y) % 3
            f = u or v
            j = lines.index(((u*f) % 3, (v*f) % 3))
            perm.append(j)
            if i == j:
                trace += 1 if f == 1 else -1
        image.add(tuple(perm))
        inv = sum(y < x for i, x in enumerate(perm) for y in perm[i+1:])
        assert det == (-1)**inv % 3
        if det == 2:
            hits = sum(i == j for i, j in enumerate(perm))
            rows[hits] += 1
            assert trace == 0
        count += 1
    assert len(image) == 24 and rows == {0: 12, 2: 12}
    print("GL2 over three elements,", count, "matrices. All 24 negative-determinant traces vanish.")


def cyclic_cases():
    count = 0
    nontrivial = 0
    for n in range(1, 101):
        for h in range(n):
            if gcd(n, h) != 1:
                continue
            p = set(range(n))
            for _ in range(n+1):
                q = {(a-h*a) % n for a in p}
                assert q <= p and {(h*a) % n for a in q} == q
                if p == q:
                    break
                p = q
            else:
                raise AssertionError("Image did not stabilize")
            assert all(sum((a+h*x) % n == x for x in q) == 1 for a in q)
            nontrivial += int(1 < len(q) < n)
            count += 1
    print("Cyclic translation groups,", count, "automorphisms including", nontrivial,
          "proper nonzero stable images")


def matrix_cases():
    # Inspect every element of GL(2,p), including nonsemisimple elements.
    count = 0
    for p in [2, 3, 5, 7]:
        v = set(product(range(p), repeat=2))
        for a, b, c, d in product(range(p), repeat=4):
            if (a*d-b*c) % p == 0:
                continue
            delta = {(x, y): ((x-a*x-b*y) % p, (y-c*x-d*y) % p) for x, y in v}
            fixed = Counter(delta.values())
            assert sum(fixed.values()) == p*p
            u = {delta[z] for z in v}
            q = {delta[z] for z in u}
            assert q <= u
            assert Counter(delta[z] for z in q) == {z: 1 for z in q}
            count += 1
    print("Two-dimensional finite vector spaces,", count, "cyclic actions")


def orbit_cases():
    # Cosets for the transitive stages of a cyclic chain to S4.
    perms = list(permutations(range(4)))
    fixed = lambda a: sum(i == b for i, b in enumerate(a))
    even = {a for a in perms if sum(y < x for i, x in enumerate(a)
             for y in a[i+1:]) % 2 == 0}
    klein = {a for a in even if fixed(a) in (0, 4)}
    assert len(klein) == 4 and len(even) == 12
    for a in perms:
        coset = {tuple(a[b[i]] for i in range(4)) for b in klein}
        assert sum(map(fixed, coset)) == 4
    assert sum(fixed(a) for a in perms if a not in even) == 12
    print("S4 coset checks for transitive V4 and A4")


def midpoint_cases():
    count = 0
    for v in product(range(4), repeat=4):
        p = set(permutations(v))
        for x in p:
            y = tuple(2*b-a for a, b in zip(x, v))
            assert (y in p) == (x == v)
            count += 1
    print("Weight vectors,", count, "midpoint checks with repeats")


def angular_cases():
    # Rational points on the circle with both square roots in the
    # expression for the squared correlation evaluated symbolically.
    samples = []
    for n in range(1, 29):
        for m in range(n+1):
            if gcd(m, n) > 1 or 2*m*n > n*n-m*m:
                continue
            x, y = F(n*n-m*m, n*n+m*m), F(2*m*n, n*n+m*m)
            r, f = 2*x*y, x
            assert 0 <= r <= 1 and 2*f*f-1 >= 0
            assert (2*f*f-1)**2 == 1-r*r
            samples.append((r, f))
    checks = 0
    for (r, f), (t, g) in product(samples, repeat=2):
        for a in (F(1, 9), F(1, 2), F(7, 9)):
            x = a*f+(1-a)*g
            delta = a*r*r+(1-a)*t*t
            assert F(1, 2) <= x*x <= 1
            assert delta <= 4*x*x*(1-x*x)
            checks += 1
    print("Rational two-class distributions,", checks, "angular bounds")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require assertions")
    four_point_test()
    cyclic_cases()
    matrix_cases()
    orbit_cases()
    midpoint_cases()
    angular_cases()
