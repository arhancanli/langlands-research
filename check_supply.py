"""Exact small-order lattice and tree tests. Python standard library only."""
from fractions import Fraction as F
from itertools import product, combinations


def subspaces(p, d, length):
    """Unique reduced row echelon forms of codimension at most length."""
    for r in range(d, d - length - 1, -1):
        for piv in combinations(range(d), r):
            free = [(i, j) for i, c in enumerate(piv)
                    for j in range(c + 1, d) if j not in piv]
            base = [[int(c == j) for j in range(d)] for c in piv]
            for values in product(range(p), repeat=len(free)):
                for (i, j), t in zip(free, values):
                    base[i][j] = t
                yield piv, base


def inside(w, sub, p):
    piv, base = sub
    z = list(w)
    for i, row in zip(piv, base):
        a = z[i] % p
        if a:
            for j in range(i, len(z)):
                z[j] -= a * row[j]
    return all(x % p == 0 for x in z)


def by_t(row, a=1):
    return [0] * (2*a) + row[:len(row)-2*a]


def by_v(row, case, p):
    # Coordinates are interleaved in 1,v,t,tv,..., with v^2 as below.
    z = [0] * len(row)
    for i in range(0, len(row), 2):
        a, b = row[i:i+2]
        z[i+1] += a
        if case == "split":      # v^2 = v
            z[i+1] += b
        elif case == "inert":    # nonsplit at t=0
            z[i] += (1 if p == 2 else 2)*b
            z[i+1] += b if p == 2 else 0
        elif case == "ramified":  # v^2 = t, inseparable for p=2
            if i+2 < len(row):
                z[i+2] += b
        else:
            raise ValueError(case)
    return z


def spans_order(base, p, case):
    # Its O-span is O iff reduction is nonzero at each closed point above t.
    if case == "ramified":
        return any(x[0] for x in base)
    if case == "split":
        return any(x[0] for x in base) and any((x[0]+x[1]) % p for x in base)
    return any(x[0] or x[1] for x in base)


def lattice(p, n):
    assert p in (2, 3, 5)
    cases = "inert", "split", "ramified"
    counts = {c: [[0]*(n+1) for _ in range(n+1)] for c in cases}
    tested = invariant = 0
    for piv, rows in subspaces(p, 2*n, n):
        tested += 1
        if not all(inside(by_t(x), (piv, rows), p) for x in rows):
            continue
        invariant += 1
        for c in cases:
            if not spans_order(rows, p, c):
                continue
            colength = 2*n-len(rows)
            for a in range(n+1):
                if all(inside(by_t(by_v(x, c, p), a), (piv, rows), p) for x in rows):
                    counts[c][a][colength] += 1
    for c, sign in zip(cases, (1, -1, 0)):
        for a in range(n+1):
            predicted = [1] + [(p+sign)*p**(i-1) if i <= a else 0
                               for i in range(1, n+1)]
            assert counts[c][a] == predicted
            if a:
                assert (sum(counts[c][a]) == p**a) == (sign == -1)
    print("lattices", p, n, "subspaces", tested, "t-stable", invariant,
          "full bounds", *(sum(counts[c][n]) for c in cases))


def polynomials():
    # Coefficient lists of S_n, low degree first.
    f, g = [1], [0, 1]
    yield f
    yield g
    for _ in range(119):
        z = [0] + g
        for i, x in enumerate(f):
            z[i] -= x
        f, g = g, z
        yield g


def moments(q, n):
    # Count the walks by their distance from the starting vertex.
    z = [1]
    for _ in range(n+1):
        yield z[0]
        v = [0]*(len(z)+1)
        for i, count in enumerate(z):
            v[i+1] += (q if i else q+1)*count
            if i:
                v[i-1] += count
        z = v


def tree():
    s = list(polynomials())
    P = s[120].copy()
    for i, x in enumerate(s[118]):
        P[i] -= x
    P[0] += 2  # 4 times the normalized test
    assert all(not P[i] for i in range(1, 121, 2))
    assert sum(map(abs, P)) <= 4*2**120
    for q in (2, 3, 4, 5, 7, 11, 19, 23, 81, 1024, 10007):
        a = list(moments(q, 120))
        for j in range(61):
            v = sum(F(a[i]*s[2*j][i], q**(i//2)) for i in range(0, 2*j+1, 2))
            assert v == F(1, q**j)
        t = sum(F(a[i]*P[i], q**(i//2)) for i in range(0, 121, 2))/4
        assert 0 <= t == F(1, 2)+F(1-q, 4*q**60) < F(1, 2)
        assert 1 - t > F(1, 2)  # A reversed sign fails the needed inequality.
    # Evaluate at z+1/z in Z[z]/(z^120 - 1). No floating-point roots.
    h = [0]*120
    for coeff in reversed(P):
        h = [h[(i-1) % 120] + h[(i+1) % 120] for i in range(120)]
        h[0] += coeff
    assert h == [4]+[0]*119
    print("tree", 11*61, "even moments, 120th-root identity, 11 reversed signs rejected")


def constants():
    # Square both sides of estimates for positive radicals.
    for q in (2, 3, 4, 5, 7):
        for j in range(2 if q == 2 else 1, 25):
            assert F(61, 100)**2 * (j*F(25-j, 25))**2 * q**j >= 1
    assert F(5, 8) < F(55, 100)*(F(24, 25)*F(707, 1000)+F(23, 50))
    assert F(707, 1000)**2 < F(1, 2)
    assert F(2, 2**12 * 25) / F(414, 1000) < F(1, 1000)
    assert F(15, 8)**16 < 2**15
    assert (2*F(15, 8))**16 < 2**31
    assert (4*F(15, 8))**16 < 3**31
    assert F(1, 16)-F(11, 2*512) > F(1, 32)
    print("PASS rational checks on field, margin and moment constants")


if __name__ == "__main__":
    for p, n in [(2, 1), (2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (5, 2)]:
        lattice(p, n)
    tree()
    constants()
