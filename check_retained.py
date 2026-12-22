"""Exact small stress tests for the Arthur filtration argument."""
from fractions import Fraction
from itertools import product, permutations


def rank(rows, modulus):
    a = [list(row) for row in rows]
    r = 0
    for k in range(len(a[0])):
        i = next((i for i in range(r, len(a)) if a[i][k] % modulus), None)
        if i is None:
            continue
        a[r], a[i] = a[i], a[r]
        a[r] = [x * pow(a[r][k], -1, modulus) % modulus for x in a[r]]
        for j in range(r + 1, len(a)):
            a[j] = [(x - a[j][k] * y) % modulus for x, y in zip(a[j], a[r])]
        r += 1
    return r


def central_lifts():
    # Two degree coordinates with a non-diagonal lattice whose columns
    # are (d,0), (b,e). Translation is allowed by either column.
    count = 0
    rejected = 0
    for d, e in product(range(1, 6), repeat=2):
        for b in range(d):
            def reduce(x, y):
                v, j = divmod(y, e)
                u, i = divmod(x - b * v, d)
                return (i, j), (u, v)

            for x, y in product(range(-8, 9), repeat=2):
                (i, j), (u, v) = reduce(x, y)
                assert (x, y) == (i + d * u + b * v, j + e * v)
                for a, t in ((-2, 1), (0, -1), (0, 0), (1, 0), (3, -4)):
                    target = x + a * d + b * t, y + t * e
                    assert reduce(*target) == ((i, j), (u + a, v + t))
                    count += 1
                    # An adjustment ignoring the off-diagonal entry fails.
                    if reduce(x + a * d, y + t * e)[0] != (i, j):
                        rejected += 1
    assert rejected
    print("Exact degree corrections", count, "incorrect diagonal shortcuts detected", rejected)


def span_checks():
    # R acts by cyclic degree shifts. A generator mixing different
    # coarse degrees can generate downstairs and still miss a frequency
    # upstairs. Splitting into homogeneous pieces repairs the lift.
    examples = misses = 0
    for n in range(2, 16):
        for d in range(1, n):
            if n % d:
                continue
            for p in (2, 3, 5, 7):
                for r in range(1, d):
                    for a in range(1, p):
                        def orbit(m, split):
                            return [[int(i == j) + (0 if split else
                                    a * int(i == (j + r) % m)) for i in range(m)]
                                    for j in range(m)]
                        if rank(orbit(d, False), p) < d:
                            continue
                        examples += 1
                        misses += int(rank(orbit(n, False), p) < n)
                        assert rank(orbit(n, True), p) == n
    assert misses
    print("Spanning families after homogeneous splitting", examples,
          "failures without splitting", misses)


def compose(a, b):
    return tuple(a[i] for i in b)


def twisted_selector():
    # Direct permutation traces for the outer factor swap on S3 x S3.
    s = list(permutations(range(3)))
    group = list(product(s, repeat=2))

    def mul(a, b):
        return compose(a[0], b[0]), compose(a[1], b[1])

    def inv(a):
        return tuple(tuple(h.index(i) for i in range(3)) for h in a)

    def twist(a):
        return a[1], a[0]

    def twisted(a, g):
        return mul(mul(inv(g), a), twist(g))

    classes = set(frozenset(twisted(a, g) for g in group) for a in group)
    assert len(classes) == 3
    tests = 0
    for a in group:
        traces = {d: sum(mul(a, mul(twist(g), inv(d))) == g
                         for g in group) for d in group}
        for orbit in classes:
            assert sum(traces[d] for d in orbit) == len(group) * int(a in orbit)
            tests += 1
    # A singleton that is not a twisted class gives an average.
    identity = (s[0], s[0])
    assert 0 < sum(twisted(identity, g) == identity for g in group) < len(group)
    print("Twisted character projections", tests, "classes", sorted(map(len, classes)))


def normal_series():
    # Compute symmetric powers by an independent monomial enumeration.
    from itertools import combinations_with_replacement
    from math import comb, prod
    tests = 0
    for q in (2, 3, 4, 5, 7):
        for weights in ((0,), (0, 0), (0, 2, 0), (4, 0, 2, 0)):
            n = len(weights)
            for signs in product((-1, 1), repeat=n):
                roots = [Fraction(sign, q ** (1 + w // 2))
                         for sign, w in zip(signs, weights)]
                det = prod(1 - r for r in roots)
                factor = (1 - Fraction(1, q)) ** (-n)
                part = 0
                for j in range(10):
                    layer = sum(prod(t) for t in combinations_with_replacement(roots, j))
                    assert abs(layer) <= Fraction(comb(j + n - 1, n - 1), q ** j)
                    part += layer
                    factor -= Fraction(comb(j + n - 1, n - 1), q ** j)
                    assert abs(1 / det - part) <= factor
                    tests += 1
    print("Exact normal-character tail bounds", tests)


if __name__ == "__main__":
    central_lifts()
    span_checks()
    twisted_selector()
    normal_series()
