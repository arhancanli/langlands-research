"""Finite controls for the primary quotient, weight test and extreme locus.

Uses exact finite fields, including all mixed subspaces in selected weight
spaces. It does not implement a categorical trace.
"""
from itertools import combinations, permutations, product
from math import prod


def vectors(q, n):
    return product(range(q), repeat=n)


def quotient():
    # U is an extension of two coupled Jordan blocks.  In split coordinates
    # it is V plus a length 3 block at 1. The displayed f uses all shears.
    q = 3

    def jordan(x, a):
        return tuple((a * y + z) % q for y, z in zip(x, x[1:] + (0,)))

    def add(x, y, sign=1):
        return tuple((a + sign * b) % q for a, b in zip(x, y))

    def g(x):
        return x[1]

    def t(x):
        return jordan(x, 2)

    def p(x):
        # Specialized polynomial (X-1)(X-2).
        z = add(t(x), x, -2)
        return add(t(z), z, -1)

    zero = (0, 0, 0)
    top = (0, 0, 1)
    assert g(top) == 0 and g(t(top)) != 0
    assert p(p(top)) != zero
    for x in vectors(q, 3):
        assert p(p(p(x))) == zero
        assert (add(t(x), x, -1) == zero) == (x == zero)

    total = primary = strict = lost_inj = lost_kill = 0
    for d in vectors(q, 3):
        def linear(y):
            return tuple((a * b) % q for a, b in zip(d, y))

        def f(pair):
            x, y = pair
            return add(x, linear(y))

        def s(pair):
            ynew = jordan(pair[1], 1)
            return add(t(f(pair)), linear(ynew), -1), ynew

        def delta(pair):
            return tuple(add(a, b, -1) for a, b in zip(s(pair), pair))

        def inside(pair):
            return f(pair)[1:] == (0, 0) and pair[1][1:] == (0, 0)

        for z in vectors(q, 6):
            total += 1
            v = z[:3], z[3:]
            assert f(s(v)) == t(f(v))
            if inside(v):
                assert inside(s(v)) and g(f(v)) == 0
            w = delta(v)
            if inside(delta(w)):
                primary += 1
                assert g(f(v)) == 0
                strict += not inside(w)
                # Replacing g by first projection breaks g(f(N))=0.
                lost_kill += f(v)[0] != 0
            # For a comparison with noninjective T-1 take T a 1-block
            # Jordan matrix of size three at eigenvalue 1 and the same N.
            # Its square after subtracting I maps everything into the line.
            assert jordan(jordan(f(v), 0), 0)[1:] == (0, 0)
            lost_inj += g(f(v)) != 0
    assert strict and lost_inj and lost_kill
    return total, primary, strict, lost_kill, lost_inj


def subspaces(q, n):
    # Every reduced row echelon basis exactly once.
    for k in range(n + 1):
        for pivots in combinations(range(n), k):
            free = [(i, j) for i, p in enumerate(pivots)
                    for j in range(p + 1, n) if j not in pivots]
            for a in vectors(q, len(free)):
                basis = [[int(j == p) for j in range(n)] for p in pivots]
                for (i, j), x in zip(free, a):
                    basis[i][j] = x
                yield pivots, basis


def contains(q, space, v):
    pivots, rows = space
    return all((a - sum(v[p] * b[i] for p, b in zip(pivots, rows))) % q == 0
               for i, a in enumerate(v))


def weights():
    q = 5
    examined = preserved = neutral = mixed = 0
    for sizes in [(2, 2), (2, 2, 2), (3, 3), (1, 3, 3), (4, 2, 2),
                  (2, 4), (1, 3, 5), (3, 3, 3), (1, 1, 5)]:
        groups = {}
        for i, n in enumerate(sizes):
            for j in range(n):
                groups.setdefault(n-1-2*j, []).append((i, j))
        keys = sorted(groups)
        choices = [list(subspaces(q, len(groups[h]))) for h in keys]

        def stable(a, eps):
            for h, (_, rows) in a.items():
                for v in rows:
                    # Basis vector v_j=F^j v_0.  E v_j=j(n-j)v_{j-1}.
                    out = {}
                    for x, (i, j) in zip(v, groups[h]):
                        if not 0 <= j - eps < sizes[i]:
                            continue
                        c = j*(sizes[i]-j) if eps == 1 else 1
                        out[i, j-eps] = (x*c) % q
                    if out:
                        h2 = h + 2 * eps
                        w = [out.get(u, 0) for u in groups[h2]]
                        if not contains(q, a[h2], w):
                            return False
            return True

        for spaces in product(*choices):
            a = dict(zip(keys, spaces))
            examined += 1
            if not stable(a, 1):
                continue
            preserved += 1
            det_weight = sum(h*len(rows) for h, (_, rows) in a.items())
            assert det_weight >= 0
            assert (det_weight == 0) == stable(a, -1)
            neutral += det_weight == 0
            mixed += any(sum(bool(x) for x in v) > 1
                         for _, rows in spaces for v in rows)
    assert mixed
    return examined, preserved, neutral, mixed

def inverse(q, a):
    n = len(a)
    b = [list(row) + [int(i == j) for j in range(n)] for i, row in enumerate(a)]
    for i in range(n):
        pivot = next((k for k in range(i, n) if b[k][i]), None)
        if pivot is None:
            return None
        b[pivot], b[i] = b[i], b[pivot]
        b[i] = [(v*pow(b[i][i], -1, q)) % q for v in b[i]]
        for k in range(n):
            if k != i:
                b[k] = [(x-b[k][i]*y) % q for x, y in zip(b[k], b[i])]
    return [row[n:] for row in b]


def det(q, b):
    n = len(b)
    return sum((-1)**sum(p[i] > p[j] for i in range(n) for j in range(i+1, n))
               * prod(b[i][p[i]] for i in range(n))
               for p in permutations(range(n))) % q


def big_cell():
    # A=F_q[t]/t^d.  The lattice k*diag(t^d I_r,I_s) modulo t^d
    # is determined by its last s columns.  Higher coefficients in the
    # first r columns have no effect.  Keep all lifts of the last s.
    count = extreme = graph_count = 0
    for q, n, r, d in [(2, 2, 1, 4), (3, 2, 1, 3), (5, 2, 1, 2),
                       (2, 3, 1, 2), (2, 3, 2, 2), (3, 3, 1, 1), (3, 3, 2, 1)]:
        s = n-r
        seen = set()
        for a in vectors(q, n*n):
            base = [a[i*n:(i+1)*n] for i in range(n)]
            ki = inverse(q, base)
            if ki is None:
                continue
            # The leading coefficient of the wedge of the old reduction
            # in the new lattice is the upper left minor of k^{-1} mod t.
            leading = det(q, [row[:r] for row in ki[:r]])
            for lift in vectors(q, n*s*(d-1)):
                count += 1
                # Expand the last columns and their multiples by t^j
                # in the residue basis, ordered by powers and then rows.
                coeff = [[row[r:] for row in base]]
                for h in range(d-1):
                    coeff.append([lift[(h*n+i)*s:(h*n+i+1)*s] for i in range(n)])
                mat = [[coeff[h-j][i][k] if h >= j else 0
                        for j in range(d) for k in range(s)]
                       for i in range(n) for h in range(d)]
                inv = inverse(q, mat[r*d:])
                assert bool(leading) == (inv is not None)
                if inv is None:
                    continue
                extreme += 1
                graph = tuple(tuple(sum(x*y for x, y in zip(row, col)) % q
                                    for col in zip(*inv)) for row in mat[:r*d])
                # Intertwining t gives precisely the radical graphs.
                for i in range(r*d):
                    for j in range(s*d):
                        left = graph[i-1][j] if i % d else 0
                        right = graph[i][j+1] if j % d < d-1 else 0
                        assert left == right
                seen.add(graph)
        assert len(seen) == q**(r*s*d)
        graph_count += len(seen)
    return count, extreme, graph_count


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions required")
    print("quotient inputs, primary, strictly generalized, failed without kill, failed without injectivity",
          *quotient())
    print("graded subspaces, raising stable, neutral, mixing coordinates", *weights())
    print("local frames modulo irrelevant lifts, maximal pole, distinct radical graphs", *big_cell())
