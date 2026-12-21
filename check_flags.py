"""Exact independent checks of the matrix calculations in claims/flags.tex.

Run with python3 -I check_flags.py. Only the standard library is used.
All matrix entries below are in coordinates before conjugation by D.
"""
from itertools import product
from math import comb
from random import Random

rng = Random(20261221)


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def add(a, b, m, sign=1):
    return [[(x + sign * y) % m for x, y in zip(u, v)] for u, v in zip(a, b)]


def mul(a, b, m):
    return [[sum(x * y for x, y in zip(u, v)) % m
             for v in zip(*b)] for u in a]


def inverse(a, m):
    n = len(a)
    u = [x + y for x, y in zip(a, eye(n))]
    for i in range(n):
        w = pow(u[i][i], -1, m)
        u[i] = [x * w % m for x in u[i]]
        for j in range(n):
            if i != j:
                z = u[j][i]
                u[j] = [(x - z * y) % m for x, y in zip(u[j], u[i])]
    assert [r[:n] for r in u] == eye(n)
    return [r[n:] for r in u]


def sub(a, rows, cols):
    return [[a[i][j] for j in cols] for i in rows]


def layout(n):
    r = n // 2
    h = n - r - 1
    a = list(range(0, 2*h, 2)) + [n-1]
    b = list(range(1, 2*h, 2)) + ([n-2] if n % 2 == 0 else [])
    assert len(a) == h + 1 and len(b) == r
    g = [0] * n
    for indices in (a, b):
        for i, t in enumerate(indices):
            g[t] = i
    return r, h, a, b, g


def phase(u, a, b, m):
    return sum(u[i][j] for w in (a, b) for i, j in zip(w, w[1:])) % m


def split(u, r, a, b, g, m, k):
    """Compute Z from the bottom row of blocks and verify both factors."""
    n = len(u)
    c = b + a
    z = mul(inverse(sub(u, a, a), m), sub(u, a, b), m)
    lower = eye(n)
    for i, row in enumerate(z):
        for j, x in enumerate(row):
            assert not x or i < j
            lower[r+i][j] = x
    v = sub(u, c, c)
    upper = mul(v, inverse(lower, m), m)
    assert mul(upper, lower, m) == v
    assert all(x == int(i == j) or (i < j and g[c[i]] < g[c[j]])
               for i, row in enumerate(upper) for j, x in enumerate(row))
    assert sum(upper[i][i+1] for i in range(n-1)) % k == phase(u, a, b, k)
    assert lower[-1] == eye(n)[-1]
    assert all(row[0] == int(i == 0) for i, row in enumerate(lower))
    return all(z[i][j] % (k ** (j-i)) == 0 for j in range(r) for i in range(j))


def upper_cell(v, g, m):
    """Block Gaussian elimination from the last grade over Z/m."""
    n = len(v)
    x = [row[:] for row in v]
    proj = eye(n)
    for grade in range(max(g), 0, -1):
        ids = [i for i, t in enumerate(g) if t == grade]
        diag = inverse(sub(x, ids, ids), m)
        for i in range(ids[0]):
            ys = mul([[x[i][t] for t in ids]], diag, m)[0]
            for j, y in zip(ids, ys):
                proj[i][j] = y
                x[i] = [(z - y * w) % m for z, w in zip(x[i], x[j])]
    assert mul(proj, x, m) == v
    assert all(not x[i][j] for i in range(n) for j in range(n) if g[i] < g[j])
    return proj, x


def congruence(u, a, b, g, m, k):
    n = len(u)
    z = [[(k * rng.randrange(m // k) + (i == j)) % m
          for j in range(n)] for i in range(n)]
    u1, low = upper_cell(mul(z, u, m), g, m)
    assert phase(u1, a, b, k) == phase(u, a, b, k)
    assert all((low[i][j] - (i == j)) % k == 0
               for i in range(n) for j in range(n))
    u2, _ = upper_cell(mul(inverse(z, m), u1, m), g, m)
    assert u2 == u


def graph(g, stage, m, k):
    # Splitting a terminal block at the stage numbered j in the draft.
    j = stage
    depth = [e - j + 2 for e in g if e >= j]
    a = [[(k * rng.randrange(m // k) + (i == t)) % m
          for t in range(2)] for i in range(2)]
    b = [[k**e * rng.randrange(m // (k**e)) for _ in range(2)] for e in depth]
    c = mul(b, inverse(a, m), m)
    assert mul(c, a, m) == b
    assert all(y % (k**e) == 0 for row, e in zip(c, depth) for y in row)
    y = [[rng.randrange(m) for _ in depth] for _ in range(2)]
    x = add([[0, 0], [0, 0]], mul(y, c, m), m, -1)
    assert add(mul(x, a, m), mul(y, b, m), m) == [[0, 0], [0, 0]]
    tr = lambda v: sum(v[i][i] for i in range(len(v)))
    assert (tr(mul(a, x, m)) + tr(mul(b, y, m))) % m == 0


def exhaustive():
    for n, k in [(3, 4), (4, 3), (5, 2)]:
        r, h, a, b, g = layout(n)
        m = k**h
        slots = [(i, j) for i, j in product(range(n), repeat=2) if g[i] < g[j]]
        count = good = 0
        u = eye(n)
        for values in product(range(m), repeat=len(slots)):
            for (i, j), x in zip(slots, values):
                u[i][j] = x
            good += split(u, r, a, b, g, m, k)
            count += 1
        assert count == good * k**comb(r+1, 3)
        print(f"rank {n}, q^d={k}, exhaustive integral lower factor {good}/{count}")


def sampled():
    runs = planes = 0
    for n, p, d in product(range(3, 17), (2, 3, 5), (1, 2, 3)):
        r, h, a, b, g = layout(n)
        k = p**d
        m = k**(h+1)
        for _ in range(5):
            u = [[rng.randrange(m) if i < j else int(s == t)
                  for t, j in enumerate(g)] for s, i in enumerate(g)]
            split(u, r, a, b, g, m, k)
            congruence(u, a, b, g, m, k)
            runs += 1
            for j in range(2, h+1):
                graph(g, j, m, k)
                planes += 1
    print(f"ranks 3 to 16, primes 2,3,5 and depths 1,2,3: {runs} splits and cell inversions, {planes} planes")



def exchange_checks():
    # A three-coordinate negative control. a0->a1 in the chain, a1<-b
    # in the shear. The old split left out the (-1) in position a0,b.
    g = eye(3)
    u = eye(3)
    u[0][1] = g[1][2] = 1
    v = mul(mul(g, u, 5), inverse(g, 5), 5)
    assert v[0][2] == 4
    cnt = 0
    for n, m in product(range(3, 19), (4, 9, 25)):
        r, h, a, b, _ = layout(n)
        nodes = range(n)
        for s in range(h):
            grade = lambda s: {**{x: j for j, x in enumerate(a)},
                               **{x: min(s, j) for j, x in enumerate(b)}}
            old, new = grade(s), grade(s+1)
            w = b[s+1:]
            active = {a[s], b[s]}
            rows = lambda z: {(x, y) for x, y in product(nodes, repeat=2) if z[x] < z[y]}
            drop_col = {(i, a[s+1]) for i in w}
            drop_row = set(product(active, w))
            same = rows(old) - drop_col
            assert same == rows(new) - drop_row
            weights = [rng.randrange(m) for _ in nodes]
            weights[a[s]] = m - 1

            def edge(u, l):
                return sum(weights[v] * u[v][z] for strand in (a, b[:l+1])
                           for v, z in zip(strand, strand[1:])) % m

            def random_u(slots):
                t = eye(n)
                for i, j in sorted(slots):
                    t[i][j] = rng.randrange(m)
                return t

            for _ in range(6):
                u = random_u(rows(old))
                d = random_u(same)
                assert edge(d, s) == edge(d, s+1)
                g = eye(n)
                for i in w:
                    g[a[s]][i] = rng.randrange(m)
                v = mul(mul(g, u, m), inverse(g, m), m)
                assert all(v[i][j] == (i == j) for i, j in product(nodes, repeat=2)
                           if (i, j) not in rows(old))
                gain = sum(g[a[s]][i] * u[i][a[s+1]] for i in w) * weights[a[s]]
                assert edge(v, s) == (edge(u, s) + gain) % m
                cnt += 1
    print(f"block exchanges: {cnt} conjugations passed, failed column-only rule reproduced")

def controls():
    # Requiring integral shear parameters loses columns for a nonunit coefficient.
    # At depth one less the projected character can change.
    total = 0
    for p, d in product((2, 3, 5), (1, 2, 3)):
        k = p**d
        for c in range(k):
            images = {c * j % k for j in range(k)}
            assert (len(images) == k) == (c % p != 0)
            total += 1
        _, _, a, b, _ = layout(5)
        u = eye(5)
        u[0][2] = k // p
        assert phase(u, a, b, k) != 0
    print(f"controls: {total} unit and nonunit shears, 9 changes of character")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("requires Python assertions")
    controls()
    exchange_checks()
    sampled()
    exhaustive()
    print("Exact finite matrix checks passed. The analytic converse is not tested here.")
