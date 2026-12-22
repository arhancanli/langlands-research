"""Finite tests for the moment argument. No analytic limits are assumed here."""
from fractions import Fraction
from itertools import combinations, product
from math import gcd


def average(values):
    v = list(values)
    return Fraction(sum(v), len(v))


def gram():
    # Exact Bernoulli tests. The target annihilates every uncentered test.
    # The energy grows linearly with the number of constraints.
    for n in range(1, 11):
        rows = list(product((0, 2), repeat=n))
        mu = [1 - sum(h - 1 for h in row) for row in rows]
        assert average(mu) == 1
        assert average(a*a for a in mu) == n + 1
        for i in range(n):
            assert average(row[i] * x for row, x in zip(rows, mu)) == 0
            assert average(row[i] for row in rows) == 1
            for j in range(n):
                want = 2 if i == j else 1
                assert average(r[i]*r[j] for r in rows) == want
        # A repeated test costs one constraint, not n.
        repeated = [2 - row[0] for row in rows]
        assert average(v*v for v in repeated) == 2
        assert average(row[0]**2 for row in rows) != 1
    print("Exact Gram matrices through 10 tests, with repeated-test control OK")


def fixed(d, f, k):
    return d if k % f == 0 else 0


def field_tests():
    # Regular actions of Z/d and Z/e and their direct product.
    tests = 0
    for d, e in product(range(1, 17), repeat=2):
        coords = list(product(range(d), range(e)))
        assert average(d*e*int(i == j == 0) for i, j in coords) == 1
        for i, j in coords:
            f = d // gcd(i, d)
            g = e // gcd(j, e)
            l = f * g // gcd(f, g)
            for k in (1, 2, 3, f, g, l, 2*l, 3*l + 1):
                actual = d*e*int(k*i % d == 0 and k*j % e == 0)
                assert fixed(d, f, k)*fixed(e, g, k) == fixed(d*e, l, k) == actual
                tests += 1
    assert average((3 * int(i == 0))**2 for i in range(3)) == 3
    print(tests, "permutation fixed-point products, with a nondisjoint failure OK")


def powers():
    for d in range(1, 65):
        for f in range(1, d+1):
            if d % f:
                continue
            for cutoff in (1, 9, 20, 79):
                trace = lambda k: ((-2)**k + 5**k)
                # Use one log q as unit. Upstairs there are d/f primes of weight f.
                up = sum((d//f)*f*trace(j*f) for j in range(1, cutoff//f+1))
                down = sum(fixed(d,f,j)*trace(j) for j in range(1,cutoff+1))
                assert up == down
    print("Prime-power transport for every residue degree in degrees 1 to 64 OK")


def weights():
    success = collisions = 0
    for a, b in combinations(range(1, 55), 2):
        rows = (-b, -a, a, b)
        values = [x + i for x in rows for i in range(4)]
        ok = len(set(values)) == len(values)
        assert ok == (a >= 2 and b-a >= 4)
        success += ok
        collisions += not ok
    # Every later gap exceeds all earlier widths.
    for d in (6, 8, 10, 12):
        lists = [[i * (d+1)**j for i in range(d)] for j in range(7)]
        for x, y in combinations(lists, 2):
            dx = {b-a for a,b in combinations(x, 2)}
            dy = {b-a for a,b in combinations(y, 2)}
            assert not dx & dy
            assert len({a+b for a,b in product(x,y)}) == d*d
    print(success, "regular four by four tensors and", collisions, "collisions, all predicted OK")


def parts(n, ceiling=None):
    if n == 0:
        yield ()
    else:
        for i in range(1, min(n, ceiling or n) + 1):
            for t in parts(n-i, i):
                yield (i,)+t


def tensor_block(a, b):
    # Sizes of Jordan blocks for the tensor sum in characteristic zero.
    return range(a+b-1, abs(a-b), -2)


def tensor(p, q):
    return tuple(sorted((c for a,b in product(p,q) for c in tensor_block(a,b)), reverse=True))


def monodromy():
    count = 0
    for n in (6, 8, 10, 12):
        trivial = (1,)*n
        full = (n,)
        for a,b in product(parts(n),repeat=2):
            left = tensor(tensor(b, trivial), a)
            right = tensor(tensor(a, trivial), b)
            assert sum(left) == n**3 and left == right
            count += 1
        assert tensor(trivial, full) == (n,)*n
        assert tensor(full, trivial) != tensor(trivial, trivial)
        for a in range(2,n):
            if n % a == 0:
                assert max(tensor_block(a,n//a)) < n
    print(count, "triple tensor monodromy comparisons and the extra-place control OK")


def roots():
    # The degree test is independent of primality once p is -1 mod n.
    checks = 0
    for n in range(3, 84):
        for j in range(2, 20):
            p = j*n - 1
            assert (p**(2*n)-1) % (n*(p*p-1)) == 0
            checks += 1
    assert (5**8 - 1) % (4*(5**2 - 1)) == 0
    assert (7**2 - 1) % (4*(7**2 - 1)) != 0
    print(checks, "coefficient-field divisibility identities OK")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Tests require Python assertions")
    gram()
    field_tests()
    powers()
    weights()
    monodromy()
    roots()
