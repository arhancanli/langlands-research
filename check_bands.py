"""Exact finite checks for Excluding a plane and a triple in rank five.

No Galois representations are constructed. A Laurent monomial is its
integer exponent vector. Coset tests include every class of A5.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import lcm


def add(x, y):
    assert len(x) == len(y)
    return tuple(a + b for a, b in zip(x, y))


def inv(x):
    return tuple(-a for a in x)


def exterior_square(xs):
    return [add(x, y) for x, y in combinations(xs, 2)]


def shift(a, xs):
    return [add(a, x) for x in xs]


def virtual_weights():
    x, y, u, z = [
        tuple(int(i == j) for j in range(4)) for i in range(4)
    ]
    r = [x, y, add(u, z), u, add(u, inv(z))]
    dual = [inv(w) for w in r]
    a, u2 = add(x, y), add(u, u)
    left = exterior_square(r) + shift(add(u, a), dual) + [u2]
    right = shift(add(a, u2), exterior_square(dual)) + shift(u, r) + [a]
    assert Counter(left) == Counter(right)
    assert Counter(left[:-1]) != Counter(right[:-1])

    # Coordinate vectors for weights of determinant-one diagonal tori.
    o = (0, 0, 0, 0)
    mixed = [x, inv(x), y, z, inv(add(y, z))]
    sl5 = [x, y, z, u, inv(add(add(x, y), add(z, u)))]
    b2 = [o, x, inv(x), y, inv(y)]
    sym4 = [(i, 0, 0, 0) for i in (-4, -2, 0, 2, 4)]
    tests = [(o in w, o in exterior_square(w)) for w in (mixed, sl5, b2, sym4)]
    assert tests == [(False, True), (False, False), (True, True), (True, True)]
    print("Exterior identity, both 16-term lists with multiplicities and four weight tests OK")


def residue_rows():
    total = 0
    for p, m, f in [(5, 1, 6), (7, 2, 6), (11, 3, 4), (17, 6, 4)]:
        modulus = p ** f - 1
        seen = {}
        for row in product(range(-m, m + 1), repeat=f):
            value = sum(h * p ** j for j, h in enumerate(row)) % modulus
            assert value not in seen
            seen[value] = row
        for value, row in seen.items():
            assert seen[p * value % modulus] == row[-1:] + row[:-1]
            assert seen[-value % modulus] == tuple(-a for a in row)
        total += len(seen)
        # At the excluded endpoint even the two constant extreme rows collide.
        upper = (p - 1) // 2 * sum(p ** i for i in range(f))
        assert upper == -upper % modulus
    centralizer = []
    for k in [2, 3, 4]:
        rev = tuple(reversed(range(k)))
        good = [s for s in permutations(range(k)) if all(
            s[rev[i]] == rev[s[i]] for i in range(k))]
        if k <= 3:
            assert set(good) == {tuple(range(k)), rev}
        else:
            assert any(all(s[s[i]] == rev[i] for i in range(k)) for s in good)
        centralizer.append(len(good))
    assert centralizer == [2, 2, 8]
    print(total, "signed rows with rotation, negation and endpoint controls OK")
    print("Centralizer sizes for ranks 2, 3, 4 are", centralizer)


def check_tiles():
    tests = 0
    for k in (2, 3):
        for m in range(1, 23):
            g = 2*m if k == 2 else m
            for q in range(1, 10):
                d = q * lcm(2, g)
                n = k * d
                shifts = [j*k*g + b + m for j in range(d // g) for b in range(g)]
                assert len(shifts) == len(set(shifts)) == d
                assert sorted(n-1-s for s in shifts) == shifts
                labels = [-m + i*g for i in range(k)]
                pairs = [(a+s, n-1-s-a) for a, s in product(labels, shifts)]
                assert sorted(pairs) == [(i, n-1-i) for i in range(n)]
                tests += 1
    print(tests, "constant and alternating local tilings OK")


def marks():
    checks = 0
    for d in range(2, 62, 2):
        order = 67
        marker = [int(i == 0)-int(i == 1) for i in range(d)]
        assert len({tuple(marker[j:] + marker[:j]) for j in range(d)}) == d
        assert sum(marker) % order == 0
        assert (-1) ** (d - 1) * (-1) == 1
        for group in range(3, 100, 2):
            for k in (2, 3):
                n = k*d
                exp = (n-1) * pow(2, -1, group) % group
                assert (2*exp - (n-1)) % group == 0
                assert (n*exp - n*(n-1)//2) % group == 0
                checks += 1
    print(checks, "odd-order determinant tests, including even-degree sign cancellation OK")


def compose(s, t):
    return tuple(s[j] for j in t)


def even(s):
    return sum(i > j for i, j in combinations(s, 2)) % 2 == 0


def cycles(s):
    unseen = set(range(len(s)))
    out = Counter()
    while unseen:
        i = min(unseen)
        size = 0
        while i in unseen:
            unseen.remove(i)
            i = s[i]
            size += 1
        out[size] += 1
    return out


def cyclic_subgroup(s):
    group = {s}
    t = compose(s, s)
    while t not in group:
        group.add(t)
        t = compose(t, s)
    return frozenset(group)


def brauer():
    # 1 = Ind(A4)1 + Ind(D10)1 - Ind(S3)1 in A5.
    group = [s for s in permutations(range(5)) if even(s)]
    c5 = cyclic_subgroup((1, 2, 3, 4, 0))
    h1 = [s for s in group if s[0] == 0]
    h2 = [s for s in group if {compose(s,t) for t in c5} == {compose(t,s) for t in c5}]
    h3 = [s for s in group if set(s[:2]) == {0, 1}]
    assert [len(h) for h in [h1, h2, h3]] == [12, 10, 6]
    cosets = []
    for h in (h1, h2, h3):
        cosets.append({frozenset(compose(s, t) for t in h) for s in group})
    for s in group:
        total = Counter()
        for weight, space in zip([1, 1, -1], cosets):
            index = {c:i for i, c in enumerate(space)}
            action = [index[frozenset(compose(s, t) for t in c)] for c in space]
            for length, number in cycles(action).items():
                total[length] += weight * number
        # Evaluates *all* coset lengths and hence the whole local factor.
        assert {k: v for k, v in total.items() if v} == {1: 1}
    assert len(group) == 60
    print("All 60 A5 coset cycle identities for the partial Euler factors OK")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Tests require Python assertions")
    virtual_weights()
    residue_rows()
    check_tiles()
    marks()
    brauer()
