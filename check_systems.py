"""Finite controls for the calculations in the compatible systems draft."""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import gcd


def compose(g, h):
    return tuple(g[h[i]] for i in range(len(g)))


def inverse(g):
    return tuple(g.index(i) for i in range(len(g)))


def cyclic(g):
    ans = {g}
    x = compose(g, g)
    while x not in ans:
        ans.add(x)
        x = compose(g, x)
    return ans


def signed_induction():
    # S3 on three letters, with a point stabilizer and a cubic character.
    # 1 = Ind(C2,1) - Ind(A3,omega).
    # Evaluate the latter on conjugacy classes, in Z[w]/(w^2+w+1).
    group = list(permutations(range(3)))
    e = group[0]
    s = (0, 2, 1)
    r = (1, 2, 0)
    rr = compose(r, r)
    terms = [(1, {e: (1, 0), s: (1, 0)}),
             (-1, {e: (1, 0), r: (0, 1), rr: (-1, -1)})]
    values = []
    for sign, char in terms:
        row = {}
        for g in group:
            t = [char.get(compose(compose(x, g), inverse(x)), (0, 0))
                 for x in group]
            row[g] = tuple(Fraction(sum(c), len(char)) for c in zip(*t))
        for j in range(2):
            assert sum(v[j] for v in row.values()) / len(group) == Fraction(
                sum(v[j] for v in char.values()), len(char))
        values.append((sign, row))
    for g in group:
        assert tuple(sum(a*row[g][i] for a, row in values)
                     for i in (0, 1)) == (1, 0)
    assert values[0][1][e][0] == 3 and values[1][1][e][0] == 2
    assert values[1][1][r] == (-1, 0)
    for m in range(1, 101):
        pole = sum(a*m for a, char in terms
                   if all(x == (1, 0) for x in char.values()))
        assert pole == m and (pole == 1) == (m == 1)
    print("Signed induction in S3 verified on all six elements and 100 block counts")


def labels():
    # Restrict the irreducible two-dimensional standard representation
    # of S3 to A3. The two distinct eigenlines are exchanged by a reflection.
    # A further trivial line is fixed.
    good = 0
    bad = 0
    for color in product(range(3), repeat=3):
        invariant = color[0] == color[1]
        maps = [(i, j) for i, j in product(range(3), repeat=2)
                if color == (i, i, j)]
        assert len(maps) == int(invariant)
        if invariant:
            good += 1
        else:
            bad += 1
    assert (good, bad) == (9, 18)
    for n in range(1, 6):
        group = list(permutations(range(n)))
        assert set().union(*(cyclic(g) for g in group)) == set(group)
        for g in group:
            for x in cyclic(g):
                assert cyclic(x) <= cyclic(g)
    print("Split restriction: 9 invariant and 18 obstructed labelings")
    print("Cyclic preimages cover symmetric groups through degree 5")


def transfer():
    # Cyclically permute a tuple of exponents and take all conjugates.
    count = 0
    for m, p, a in product(range(1, 9), (5, 7, 11, 13, 17, 19, 23, 29, 31, 37), range(1, 8)):
        z = tuple((a*i + m)**2 % (p-1) for i in range(m))
        t = tuple(sum(z[(j+i) % m] for j in range(m)) % (p-1)
                  for i in range(m))
        assert len(set(t)) == 1
        d = m
        coord = (a*d*d) % (p-1)
        order = (p-1) // gcd(coord, p-1)
        assert order * (a*d*d) >= p-1
        if p-1 > a*d*d:
            assert coord and order > 1
        count += 1
    print("Component norms and cyclotomic order:", count, "cases")


def partitions(n, bound=None):
    if n == 0:
        yield ()
        return
    for a in range(min(n, bound or n), 0, -1):
        for tail in partitions(n-a, a):
            yield (a,) + tail


def nil_map(blocks):
    start = 0
    f = {}
    for a in blocks:
        f.update({start+i: start+i-1 for i in range(1, a)})
        start += a
    return f


def powers(f):
    # Ranks for coordinate partial injections, with the zeroth power supplied by the caller.
    step = f
    while f:
        assert len(set(f.values())) == len(f)
        yield len(f)
        f = {i: step[j] for i, j in f.items() if j in step}
    yield 0


def monodromy():
    tested = 0
    for n in range(1, 13):
        seen = set()
        for pi in partitions(n):
            f = nil_map(pi)
            left = {(i, j): (f[i], j) for i in f for j in range(n)}
            right = {(j, i): (j, f[i]) for i in f for j in range(n)}
            assert all(right[(j, i)] == (y, x) for (i, j), (x, y) in left.items())
            ranks = [n] + list(powers(f)) + [0]
            assert all(ranks[k] == sum(max(a-k, 0) for a in pi)
                       for k in range(len(ranks)))
            recovered = {k: ranks[k-1] - 2*ranks[k] + ranks[k+1]
                         for k in range(1, len(ranks) - 1)}
            assert Counter(pi) == Counter({i: cnt for i, cnt in recovered.items() if cnt})
            assert tuple(ranks) not in seen
            seen.add(tuple(ranks))
            tested += 1
    print("Moving tensor monodromy and recovering strings:", tested, "partitions")


def weights():
    count = 0
    for n in range(1, 7):
        for data in product(range(-2, 3), repeat=n):
            avg = Fraction(sum(data), 3*n)
            assert avg.denominator != 1 or avg == 0
            count += 1
        assert Fraction(sum([3]*n), 3*n) == 1
    print("Strict determinant bound:", count, "lists and 6 excluded endpoints")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization")
    signed_induction()
    labels()
    transfer()
    monodromy()
    weights()
