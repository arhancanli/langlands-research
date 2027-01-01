"""Exact arithmetic and finite combinatorics for the component comparison."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import prod


def shifts():
    count = 0
    for n in range(2, 9):
        for m in (2, 3):
            N = m * n
            for gap in (1, 2, 6):
                labels = [[gap * j - 7 for j in range(n)],
                          [j * j - 3 for j in range(n)],
                          [3 * j + j // 3 for j in range(n)]]
                lo = min(min(r) for r in labels)
                hi = max(max(r) for r in labels)
                width = N * (hi - lo) + 1
                b = (-width, width) if m == 2 else (-width, 0, width)
                h = [Q(sum(col), len(labels)) for col in zip(*labels)]
                tensor_h = [x + y for y in b for x in h]
                assert all(a < c for a, c in zip(tensor_h, tensor_h[1:]))
                # All partitions by contact sets, taking the chord on each block.
                for mask in range(1 << (n - 1)):
                    cuts = [0] + [k for k in range(1, n) if mask >> (k - 1) & 1] + [n]
                    slopes = []
                    for i, j in zip(cuts, cuts[1:]):
                        slopes.extend([sum(h[i:j]) / (j - i)] * (j - i))
                    x = sorted(slopes * m)
                    assert sum(x) == sum(tensor_h)
                    a = c = 0
                    for i in range(N - 1):
                        a += tensor_h[i]
                        c += x[i]
                        assert a <= (i + 1) * hi - width < (i + 1) * lo <= c
                    count += 1
    # If the auxiliary Newton slopes are the jumps themselves, contacts can persist.
    unbalanced = sorted(x+y for x in (0, 1) for y in (-7, 7))
    reference = [-7, -6, 7, 8]
    assert all(sum(unbalanced[:i]) == sum(reference[:i]) for i in (1, 2, 3))
    print("Balanced tensors over all input contact sets through rank 8", count)


def rank_mod_p(rows, p):
    pivots = {}
    for row in rows:
        values = [x % p for x in row]
        for i in range(len(values)):
            if not values[i]:
                continue
            if i not in pivots:
                scale = pow(values[i], -1, p)
                pivots[i] = [(a * scale) % p for a in values]
                break
            values = [(a - values[i] * b) % p for a, b in zip(values, pivots[i])]
    return len(pivots)


def spectral_probes():
    # Matrix multiplication is ordinary row by column. The rank-one matrices
    # E_ii and E_ii + E_ij are idempotents for each i != j.
    for p, n, m, a in [(11, 3, 2, 5), (31, 2, 3, 5), (31, 5, 2, 5)]:
        units = [x for x in range(1, p) if pow(x, a, p) == 1]
        assert len(units) == a and a > m
        M = []
        for step in range(m):
            for z in product(units, repeat=m):
                if step == 0 and len(set(z)) != m:
                    continue
                if step:
                    # X^m - constant has no repeated roots in characteristic p.
                    assert m % p and prod(z) % p
                M.append([z[i] if (i + step) % m == j else 0
                          for i in range(m) for j in range(m)])
        assert rank_mod_p(M, p) == m*m
        P = [[int(i == u and j in (u,v)) for i in range(n) for j in range(n)]
             for u in range(n) for v in range(n)]
        assert rank_mod_p(P, p) == n*n
        assert rank_mod_p(([x*y for x in A for y in B] for A in P for B in M), p) == (n*m)**2
        diagonal = [B for B in M if B[0] != 0]
        assert rank_mod_p(diagonal, p) == m
    # In characteristic two every norm image is alternating, even though
    # the scalar matrix has zero trace in even rank.
    for n in (2,3):
        for bits in product((0,1), repeat=n*n):
            X = [(bits[i*n+j] + bits[j*n+i]) % 2 for i in range(n) for j in range(n)]
            for v in product((0, 1), repeat=n):
                assert sum(X[i*n+j] * v[i] * v[j] for i in range(n) for j in range(n)) % 2 == 0
        assert rank_mod_p(([int(i == u and j in (u,v))
                            for i in range(n) for j in range(n)]
                           for u in range(n) for v in range(n)), 2) == n*n
    print("Monomial and tensor span checks passed, including diagonal-only failure")
    print("Characteristic two norm-image and rank-one checks passed")


def signs():
    count = 0
    for p in (2,3,5,7):
        for s in range(1,4):
            N = p**s
            for exponent in range(N):
                # The local exponents add in the cyclic group of order N.
                assert (exponent + (-exponent % N)) % N == 0
                count += 1
            assert len({z % N for z in range(N)}) == N
            # Failure to arrange exact valuation makes the generator a p-th power.
            assert len({p*z % N for z in range(N)}) == N // p
            # In k[epsilon]/epsilon^2, the generator 1+epsilon is N-torsion,
            # while evaluation on its p-th power loses the tangent.
            mul = lambda u, v: (u[0]*v[0] % p, (u[0]*v[1] + u[1]*v[0]) % p)
            gen = (1, 1)
            t = (1, 0)
            for j in range(1, N + 1):
                t = mul(t, gen)
                if j == 1:
                    assert t != (1, 0)
                if j == p or j == N:
                    assert t == (1, 0)
    print("Compatible local exponents tested, with an excess-valuation control", count)


def linked(a, b):
    if a[0] > b[0]:
        return linked(b, a)
    return a[0] < b[0] <= a[1] + 1 and a[1] < b[1]


def segment_checks():
    width = 5
    pool = [(i, j) for i in range(width) for j in range(i, width)]
    generic = blocked = 0
    generic_by_support = {}
    for k in range(1, 6):
        for seg in combinations_with_replacement(pool, k):
            levels = tuple(sum(i <= x <= j for i,j in seg) for x in range(width))
            ranks = [sum(max(0, j-i+1-d) for i,j in seg) for d in range(width+2)]
            maximum = [sum(min(levels[i:i+d+1]) for i in range(width-d))
                       for d in range(width+2)]
            assert all(x <= y for x,y in zip(ranks, maximum))
            for d in range(1, width+1):
                assert ranks[d-1] - 2*ranks[d] + ranks[d+1] == sum(
                    j-i+1 == d for i,j in seg)
            bad = any(linked(a,b) for a,b in combinations(seg, 2))
            assert (ranks == maximum) == (not bad)
            if bad:
                blocked += 1
            else:
                generic += 1
                assert generic_by_support.setdefault(levels, seg) == seg
    print("Unlinked multisets with maximal monodromy ranks", generic)
    print("Linked multisets rejected by a strict rank defect", blocked)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    shifts()
    spectral_probes()
    signs()
    segment_checks()
