"""Finite controls for the first congruence test and simultaneous branch selection."""
from itertools import combinations, product
from math import prod


def parity(x):
    return bin(x).count("1") % 2


def binary_subspaces(n):
    spaces = {frozenset([0])}
    for d in range(1, n):
        spaces = {W | frozenset(x ^ v for x in W)
                  for W in spaces for v in range(1, 1 << n) if v not in W}
        for W in spaces:
            yield d, W


def binary(n, expected):
    # Row i occupies bits ni through ni+n-1. tr(A X) pairs A with X transpose.
    blocks = []
    for d, W in binary_subspaces(n):
        dual = [f for f in range(1, 1 << n) if all(parity(f & w) == 0 for w in W)]
        tests = {sum(w << (i*n) for i in range(n) if (f >> i) & 1)
                 for f in dual for w in W if w}
        assert len(tests) == (2**d - 1) * (2**(n-d) - 1)
        blocks.append((d, W, tests))
    mask = (1 << n) - 1
    elliptic = missed = 0
    for A in range(1 << (n*n)):
        rows = [(A >> (i*n)) & mask for i in range(n)]
        images = [sum(parity(r & w) << i for i, r in enumerate(rows))
                  for w in range(1 << n)]
        stable = set()
        for d, W, tests in blocks:
            inv = all(images[w] in W for w in W)
            detects = any(parity(A & X) for X in tests)
            assert detects != inv
            if inv:
                stable.add(d)
        elliptic += not stable
        missed += bool(stable) and 1 not in stable and n-1 not in stable
    assert elliptic == expected
    assert (missed > 0) == (n == 4)
    print(f"PASS F2 rank {n}: {1 << (n*n)} matrices x {len(blocks)} subspaces,"
          f" {elliptic} elliptic, {missed} reducible missed by lines and hyperplanes")


def nonprime():
    # F4 = F2[t]/(t^2+t+1), encoded as a + 2b. Absolute trace is b.
    F = range(4)
    def mul(x, y):
        a, b = x % 2, x // 2
        return (a * y) ^ (b * ((y // 2) ^ (2 * ((y % 2) ^ (y // 2)))))
    assert [x ^ mul(x, x) for x in F] == [0, 0, 1, 1]
    lines = [(1, a) for a in F] + [(0, 1)]
    elliptic = blind = 0
    for a, b, c, d in product(F, repeat=4):
        stable = False
        for x, y in lines:
            u, v = mul(a, x) ^ mul(b, y), mul(c, x) ^ mul(d, y)
            inv = (u, v) in [(mul(s, x), mul(s, y)) for s in F]
            # X = (x,y)^t (y,x). Evaluate tr(A X) by matrix entries.
            t = mul(a, mul(x,y)) ^ mul(b, mul(y,y)) ^ mul(c, mul(x,x)) ^ mul(d, mul(x,y))
            traces = {mul(s,t) for s in F}
            assert traces == ({0} if inv else set(F))
            blind += not inv and t < 2
            stable |= inv
        elliptic += not stable
    assert elliptic == 12 * 180 // 15 // 2 and blind > 0
    print(f"PASS F4 rank 2: 256 matrices x 5 lines, {elliptic} elliptic,"
          f" {blind} nonstable pairs missed without scaling")


def joint_points():
    # Products of nodal special fibres. A face records a generic branch
    # (0 or 1) or the intersection (*) at each factor.
    count = 0
    for n in range(1, 4):
        branches = list(product(range(2), repeat=n))
        faces = list(product(range(3), repeat=n))
        closure = {b: {x for x in faces if all(u == v or v == 2 for u, v in zip(b, x))}
                   for b in branches}
        for r in range(1, len(branches)+1):
            for subset in combinations(branches, r):
                support = set.union(*(closure[b] for b in subset))
                for x in support:
                    choices = [b for b in branches if x in closure[b]]
                    assert len(choices) == 2**x.count(2)
                    assert any(b in subset for b in choices)
                    if 2 not in x:
                        assert x in subset
                    count += 1
        diagonal = closure[branches[0]] | closure[branches[-1]]
        assert all({x[i] for x in diagonal} == {0,1,2} for i in range(n))
        if n > 1:
            assert branches[1] not in diagonal
    print(f"PASS {count} support/point pairs, separate projections fail for diagonal supports")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    # Number of irreducible polynomials times the size of one conjugacy class.
    for n, polys in [(2, 1), (3, 2), (4, 3)]:
        binary(n, polys * prod(2**n - 2**i for i in range(n)) // (2**n - 1))
    nonprime()
    joint_points()
