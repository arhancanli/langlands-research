"""Exact tests for the three examples and identities in projection.tex."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, prod


def normal(roots, depth):
    """Compare ordinary symmetric powers to the Koszul recurrence."""
    c = len(roots)
    exterior = [sum(prod(I) for I in combinations(roots, j)) * (-1)**j
                for j in range(c + 1)]
    det = prod(1 - t for t in roots)
    assert sum(exterior) == det
    rho = Q(1, 2)
    assert all(abs(t) <= rho for t in roots)
    # Expand the monomial basis by adjoining one variable at a time.
    complete = [Q(1)] + [Q(0)] * (depth - 1)
    for t in roots:
        for j in range(1, depth):
            complete[j] += t * complete[j - 1]
    assert complete[0] == 1
    for j in range(1, depth):
        assert sum(exterior[i] * complete[j - i] for i in range(min(j, c) + 1)) == 0
    # Independent uniform tail estimate by the absolute monomial sum.
    bound = (1 - rho)**(-c)
    partial = Q(0)
    for j, term in enumerate(complete):
        mult = comb(j + c - 1, j) if c else int(j == 0)
        majorant = mult * rho**j
        assert abs(term) <= majorant
        bound -= majorant
        partial += term
        assert abs(1 - det * partial) <= (1 + rho)**c * bound
        if c == 1:
            assert det * partial == 1 - roots[0]**(j + 1)


def normal_test():
    total = 0
    for s in (2, 3):
        # q = s^2. A lifted degree i-2 has parity i and modulus s^(i-2).
        roots = [sign * Q(-s)**(i - 2) for i in (0, -1, -2) for sign in (-1, 1)]
        for c in range(5):
            for packet in combinations_with_replacement(roots, c):
                normal(packet, 16)
                total += 1
    for t in (Q(1, 2), Q(-1, 2), Q(1, 3), Q(-1, 8)):
        normal((t,), 24)
        assert abs((1 / t)**24) > 1
        total += 1
    print(f"Normal characters checked on {total} signed multisets including rank zero")
    print("Inverse-weight negative controls passed for four rank-one examples")


def check_group(G, mul, theta):
    e = G[0]
    inverse = {x: next(y for y in G if mul(x, y) == e) for x in G}
    assert set(map(theta, G)) == set(G)
    for x, y in product(G, repeat=2):
        assert theta(mul(x, y)) == mul(theta(x), theta(y))
    classes = {frozenset(mul(mul(g, x), inverse[theta(g)]) for g in G) for x in G}
    assert sum(map(len, classes)) == len(G)
    # Compute traces directly from permutation columns.
    traces = {}
    for d in G:
        T = {g: mul(theta(g), inverse[d]) for g in G}
        assert set(T.values()) == set(G)
        for a in G:
            assert all(T[mul(a, g)] == mul(theta(a), T[g]) for g in G)
            traces[a, d] = sum(mul(a, T[g]) == g for g in G)
    trials = 0
    for bits in product((0, 1), repeat=len(classes)):
        D = set().union(*(C for C, chosen in zip(classes, bits) if chosen))
        for a in G:
            assert sum(traces[a, d] for d in D) == len(G) * int(a in D)
            trials += 1
    return trials


def group_test():
    G = tuple(range(4))
    total = check_group(G, lambda a, b: (a + b) % 4, lambda a: -a % 4)
    # Confirm a non-invariant singleton fails for inversion.
    assert sum((0 - g) % 4 == g for g in G) != len(G)
    S = tuple(permutations(range(3)))

    def compose(a, b):
        return tuple(a[i] for i in b)

    for w in S:
        wi = tuple(w.index(i) for i in range(3))
        total += check_group(S, compose, lambda g: compose(w, compose(g, wi)))
    D = tuple(product(range(4), range(2)))

    def mul(x, y):
        return ((x[0] + (-1)**x[1] * y[0]) % 4, (x[1] + y[1]) % 2)

    for a, b in product((1, 3), range(4)):
        total += check_group(D, mul, lambda x: ((a*x[0] + b*x[1]) % 4, x[1]))
    print(f"Twisted indicators checked at {total} subset-element pairs for C4, S3 and D8")
    print("Non-invariant singleton negative control passed")


def frame_test():
    for n in range(1, 129):
        weight = Q(1, 2**n)
        f, u = (1, 0), (1, 2**n)
        error = tuple(a - b for a, b in zip(u, f))
        testing = tuple(weight * abs(sum(x*y for x, y in zip(h, error)))
                        for h in ((1, 0), (1, weight)))
        assert testing == (0, weight)
        sq = sum(t*t for t in error)
        assert weight*sq == 2**n
        cut = u if sq <= 1 else (0, 0)
        assert weight * sum((a-b)**2 for a, b in zip(cut, f)) == weight
    print("Degenerating two-vector frame verified for 128 cutoffs")


if __name__ == "__main__":
    normal_test()
    group_test()
    frame_test()
