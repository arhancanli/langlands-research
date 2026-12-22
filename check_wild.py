"""Small exact tests of residue degrees, tame equivariance and descent.

The finite controls do not test the étale patching or Brauer purity theorem.
All polynomials in this script are represented in increasing degree.
"""

from fractions import Fraction
from itertools import product
from math import gcd


def ensure(ok, why):
    if not ok:
        raise ArithmeticError(why)


class Field:
    """Tiny explicitly presented extensions for testing the Frobenius equations."""

    def __init__(self, p, poly):
        self.p = p
        self.poly = poly
        self.d = len(poly)-1
        self.zero = (0,)*self.d
        self.one = (1,)+(0,)*(self.d-1)
        self.all = list(product(range(p), repeat=self.d))
        ensure(poly[-1] == 1, "monic")
        for x in self.all:
            if x != self.zero:
                ensure(self.power(x, len(self.all)-1) == self.one, (p, poly, x))

    def mul(self, x, y):
        z = [0]*(self.d*2-1)
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                z[i+j] += a*b
        for i in reversed(range(self.d, len(z))):
            c = z[i]
            for j, b in enumerate(self.poly):
                z[i-self.d+j] -= c*b
        return tuple(a % self.p for a in z[:self.d])

    def diff(self, x, y):
        return tuple((a-b) % self.p for a, b in zip(x, y))

    def power(self, x, n):
        y = self.one
        while n:
            if n % 2:
                y = self.mul(y, x)
            x = self.mul(x, x)
            n //= 2
        return y


def degree_controls():
    degrees = discarded = cycles = 0
    counterexample = False
    for p, poly in [(2, (1, 1, 1)), (2, (1, 1, 0, 0, 1)),
                    (2, (1, 1, 0, 0, 0, 0, 1)), (3, (1, 0, 1)),
                    (3, (1, 2, 0, 1)), (5, (2, 0, 1))]:
        k = Field(p, poly)
        for n in range(1, 2*k.d+1):
            D = p**n
            for y in k.all:
                c = k.diff(k.power(y, D), y)
                if c == k.zero:
                    continue
                if p == 2 and k.d == 4 and D == 4:
                    # The lower field is all of F_16. This solution already
                    # has degree one. The fourth power does not fix F_16.
                    counterexample = True
                for r in range(1, k.d+1):
                    if k.d % r != 0 or k.power(c, p**r) != c:
                        continue
                    f = k.d//r
                    if n % r != 0:
                        discarded += int(f % p != 0)
                        continue
                    degrees += 1
                    ensure(f % p == 0, (p, poly, n, y, r))
                    z = y
                    for j in range(1, p+1):
                        z = k.power(z, D)
                        ensure(k.diff(z, y) == tuple((j*v) % p for v in c), "translation")
                        ensure((z == y) == (j == p), "period")
                        cycles += 1
    ensure(counterexample and discarded and degrees, "no negative control")
    print("Residue degree checks", degrees, "Frobenius iterates", cycles)
    print("Failures after dropping the fixed-field hypothesis", discarded)


def substitutions():
    tests = broken = 0
    for p, m, D in [(2, 3, 4), (2, 7, 8), (3, 4, 9), (5, 3, 25), (7, 2, 7)]:
        ensure(gcd(m, p) == 1 and (D-1) % m == 0, (p, m))
        for x, a in product(range(-5, 6), range(1, 8)):
            w = x**D-a**(D-1)*x
            z = x**m
            ensure(w**m == z*(z**((D-1)//m)-a**(D-1))**m, "descent")
            tests += 1
            bad = x**(D+1)-a**D*x
            broken += bad**m != z*(z**(D//m)-a**D)**m
    print("Equivariant substitution checks", tests, "faulty exponents detected", broken)
    ensure(broken, "mutation")


def radii():
    orderings = 0
    for vals in product(range(1, 6), repeat=4):
        points = list(map(Fraction, vals))
        n = len(set(points))
        for i in range(n):
            s = max(points)
            D = [4, 16, 4, 64][i]
            a = s/D
            new = []
            for b in points:
                if b == s:
                    continue
                x = b/D
                ensure(min(D*x, (D-1)*a+x) == b and x < a, "outer valuation")
                new.extend([x]*3)
            points = new
            ensure(len(set(points)) == n-i-1, "termination")
        ensure(not points, vals)
        orderings += 1
    print("Nested valuation lists, including splitting and repetitions", orderings)


def obstruction():
    # C_4 -> C_2. The generator of C_2 has no lift of order two.
    # Pull back by a cyclic group of larger order and compute when
    # the obstruction disappears. Test the defect cocycle separately.
    checks = solutions = 0
    for p in (2, 3, 5, 7):
        sec = list(range(p))
        def defect(a, b):
            return ((sec[a]+sec[b]-sec[(a+b) % p])//p) % p
        for a, b, c in product(range(p), repeat=3):
            ensure((defect(a, b)+defect((a+b) % p, c)-
                    defect(b, c)-defect(a, (b+c) % p)) % p == 0, "cocycle")
            checks += 1
        for index in range(1, p*3+1):
            lifts = [x for x in range(p*p) if x % p == 1 and x*index*p % (p*p) == 0]
            ensure(bool(lifts) == (index % p == 0), "restriction")
            solutions += len(lifts)
    print("Central extension identities", checks, "homomorphic lifts", solutions)


def nonsplit():
    # In the S_3 example the involution has only one invariant line.
    # Its square is 1, and (F-1)^2 is zero. Diagonalizing it would
    # discard part of the two-dimensional permutation module.
    vectors = list(product(range(2), repeat=2))
    swap = lambda x: (x[1], x[0])
    tr = lambda x: ((x[0]+x[1]) % 2,)*2
    fixed = [x for x in vectors if x == swap(x)]
    ensure(len(fixed) == 2 and {tr(x) for x in vectors} == set(fixed), "involution")
    ensure(all(tr(tr(x)) == (0, 0) for x in vectors), "nilpotent part")
    print("Involution in characteristic two, fixed dimension 1, module dimension 2")


if __name__ == "__main__":
    degree_controls()
    substitutions()
    radii()
    obstruction()
    nonsplit()
