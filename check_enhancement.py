"""Exact stress tests of the specialization and quotient arguments."""
from fractions import Fraction as Q
from itertools import product, permutations


def two_terms():
    # The Koszul complex on t^k over Q[t]/t^n. Encode a monomial by
    # its exponent with n for zero. A chain map is a pair (bottom, top).
    comparisons = ghosts = 0
    for n in range(2, 17):
        def mul(a, b):
            return min(n, a+b)
        for k in range(1, n):
            maps = [(a, b) for a, b in product(range(n+1), repeat=2)
                    if mul(k, a) == mul(k, b)]
            null = {(mul(k, s), mul(k, s)) for s in range(n+1)}
            # H^0 is R/(t^k), H^-1 is t^(n-k)R.
            top = [(a, b) for a, b in maps if b >= k]
            low = [(a, b) for a, b in maps if mul(n-k, a) == n]
            hidden = (set(top) & set(low)) - null
            assert (max(k, n-k), n) in hidden
            ghosts += len(hidden)
            for (a, b), (c, d) in product(top, low):
                assert (mul(a, c), mul(b, d)) in null
                comparisons += 1
    print("Koszul products null-homotopic", comparisons)
    print("Individual maps zero on both cohomology groups but nonzero up to homotopy", ghosts)


def matmul(A, B):
    a, b, c, d = A
    e, f, g, h = B
    return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h


def corners():
    # Compute over Q. Detect all products by testing a matrix unit basis.
    basis = tuple(tuple(int(i == j) for i in range(4)) for j in range(4))
    zero = (0,)*4
    projections = [m for m in product(range(-4, 5), repeat=4)
                   if m != zero and matmul(m, m) == m]

    def hits(p, b, algebra):
        return any(matmul(matmul(matmul(matmul(p, r), b), s), p) != zero
                   for r, s in product(algebra, repeat=2))
    for p, b in product(projections, repeat=2):
        assert hits(p, b, basis)
    upper = (basis[0], basis[1], basis[3])
    p, b = basis[0], basis[3]
    assert not hits(p, b, upper)
    assert matmul(matmul(p, basis[1]), b) == basis[1]
    print("Nonzero rational idempotent pairs with a nonzero composite", len(projections)**2)
    print("Upper triangular module detects the need for a simple quotient")


def group():
    # A finite check distinguishing simultaneous lifts and individual lifts.
    S = tuple(permutations(range(4)))
    def compose(a, b):
        return tuple(a[i] for i in b)
    def inverse(a):
        return tuple(a.index(i) for i in range(4))
    def conjugate(g, x):
        return compose(compose(g, x), inverse(g))
    H = {x for x in S if x[0] == 0}
    P = {x: {g for g in S if conjugate(g, x) in H} for x in S}
    count = failed = 0
    for x, y, z in product(S, repeat=3):
        common = P[x] & P[y] & P[z]
        points = [i for i in range(4) if x[i] == y[i] == z[i] == i]
        assert len(common) == len(H) * len(points)
        if P[x] and P[y] and P[z] and not common:
            failed += 1
        count += 1
    assert failed > 0
    print("Simultaneous conjugation tests", count, "failures of individual-to-tuple inference", failed)


def norms():
    count = 0
    for a, b in product(range(1, 11), repeat=2):
        W = [[Q(j, 2) for j in range(1-n, n, 2)] for n in (a, b)]
        baseline = sum(x*x for strand in W for x in strand)
        for i, j in product(range(-3, 4), repeat=2):
            c, d = Q(i, 3), Q(j, 4)
            total = sum((x+r)**2 for strand, r in zip(W, (c, d)) for x in strand)
            assert total == baseline + a*c*c + b*d*d
            assert (total == baseline) == (i == j == 0)
            count += 1
    print("Rational diagonal norm comparisons", count)


if __name__ == "__main__":
    two_terms()
    corners()
    group()
    norms()
