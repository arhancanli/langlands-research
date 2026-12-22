"""Exact root, cyclic-lattice and jet calculations for the collision argument.

Only finite arithmetic is tested here. No routine implements sheaf theory.
"""

from fractions import Fraction as F
from itertools import product


def check(b, *data):
    if not b:
        raise ValueError(data)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def mv(a, x):
    return tuple(dot(row, x) for row in a)


def rref(a, p):
    a = [[v % p for v in r] for r in a]
    piv = []
    for j in range(len(a[0]) if a else 0):
        i = len(piv)
        r = next((l for l in range(i, len(a)) if a[l][j]), None)
        if r is None:
            continue
        a[r], a[i] = a[i], a[r]
        iv = pow(a[i][j], -1, p)
        a[i] = [(v*iv) % p for v in a[i]]
        for k in range(len(a)):
            if k != i and a[k][j]:
                a[k] = [(x-a[k][j]*v) % p for x, v in zip(a[k], a[i])]
        piv.append(j)
    return a, piv


def solve(a, b):
    rows = [[F(z) for z in r]+[F(v)] for r, v in zip(a, b)]
    for j in range(len(a)):
        rows[j] = [v/rows[j][j] for v in rows[j]]
        for i in range(len(a)):
            if i != j:
                rows[i] = [u-rows[i][j]*v for u, v in zip(rows[i], rows[j])]
    return [r[-1] for r in rows]


def diagram(n):
    # A trivalent vertex with arms of lengths 1, 2, n-4.
    edges = [(0, 1), (0, 2), (2, 3), (0, 4)] + [(i-1, i) for i in range(5, n)]
    return [[2 if i == j else -int(tuple(sorted((i, j))) in edges)
             for j in range(n)] for i in range(n)]


def roots(a):
    n = len(a)
    todo = [tuple(int(i == j) for i in range(n)) for j in range(n)]
    seen = set(todo)
    while todo:
        x = todo.pop()
        for j, v in enumerate(mv(a, x)):
            y = list(x)
            y[j] -= v
            if tuple(y) not in seen:
                seen.add(tuple(y))
                todo.append(tuple(y))
    check(len(seen) == {6:72, 7:126, 8:240}[n], n, len(seen))
    return sorted(x for x in seen if min(x) >= 0)


def root_test(n, p):
    a = diagram(n)
    pos = roots(a)
    idx = list(range(n))
    check(len(rref(a, p)[1]) == n, "ambient")
    count, actual, dims = 0, 0, set()
    for mask in product([0, 1], repeat=n):
        I = [i for i in idx if mask[i]]
        b, piv = rref([[a[i][j] for j in I] for i in I], p)
        if len(piv) == len(I):
            continue
        count += 1
        check(len(piv)+1 == len(I), "radical", I)
        j = next(i for i in range(len(I)) if i not in piv)
        h = [0]*n
        h[I[j]] = 1
        for i, row in zip(piv, b):
            h[I[i]] = -row[j] % p
        path = [i for i in I if h[i]]
        check(len(path) == p-1, path)
        deg = {i: sum(a[i][j] == -1 for j in path) for i in path}
        check(sorted(deg.values()) == [1, 1]+[2]*(p-3), deg)
        check(all(a[i][j] == 0 for i in path for j in I if not h[j]), I)
        root_values = mv(a, h)
        check(all(root_values[i] % p == 0 for i in I), I)
        if any(not dot(x, root_values) % p and any(x[i] and not mask[i] for i in idx)
               for x in pos):
            continue
        actual += 1
        start = min(i for i in path if deg[i] == 1)
        # A genuine integral coroot-lattice cocharacter, dominant outside M.
        e = 9-n
        lift = e*pow(e, -1, p)
        lam = solve(a, [lift if i == start else e*int(i not in I) for i in idx])
        corr = solve([[a[i][j] for j in path] for i in path],
                     [(lift-1)*int(i == start) for i in path])
        for i, t in zip(path, corr):
            lam[i] -= t
        check(all(v.denominator == 1 for v in lam), lam)
        weights = mv(a, [int(v) for v in lam])
        check(all(weights[i] == int(i == start) for i in I), path)
        check(all(weights[i] > 0 for i in idx if i not in I), weights)
        check(dot(h, weights) % p == h[start] != 0, h)
        dims.add(sum(dot(x, weights) for x in pos))
    check(count and actual, "non-vacuity")
    print(f"E{n} mod {p}: {len(pos)} positive roots, {count} singular subdiagrams, "
          f"{actual} exact centralizer diagrams, orbit dimensions {sorted(dims)}")


def lin(a, x, b, y, p):
    return [[(a*u+b*v) % p for u, v in zip(r, s)] for r, s in zip(x, y)]


def mul(x, y, p):
    return [[dot(r, col) % p for col in zip(*y)] for r in x]


def rank(a, p):
    return len(rref(a, p)[1])


def flat(x):
    return [v for row in x for v in row]


def matrix_test(p):
    idx = range(p)
    pairs = list(product(idx, repeat=2))
    zero = [[0]*p for i in idx]
    eye = [[int(i == j) for j in idx] for i in idx]
    shift = [[int(i+1 == j) for j in idx] for i in idx]
    # Coordinate order (t v_1, v_p, v_{p-1}, ..., v_2).
    for b in idx:
        outgoing = [r[:] for r in shift]
        outgoing[0][1] = b
        check(rank(outgoing, p) == (p-1 if b else p-2), b)
    good = bad = 0
    for trial in range(3):
        # X need not be the standard Jordan block.
        x = lin(1, shift, trial, mul(shift, shift, p), p)
        powers = [eye]
        for _ in idx:
            powers.append(mul(powers[-1], x, p))
        check(powers[p] == zero and rank(powers[p-1], p) == 1, "block")
        # Jacobian of e_1,...,e_p via the adjugate identity at a nilpotent.
        de = [[((-1)**k * powers[k][j][i]) % p for i, j in pairs] for k in idx]
        check(rank(de, p) == p, "divisor")
        c = trial+1
        series = [c, 0] + [(j*j + trial*j+1) % p for j in range(2, 2*p)]
        constant = lin(c, eye, 0, zero, p)
        tail = zero
        for j in range(2, p):
            tail = lin(1, tail, series[j], powers[j], p)
        # Derivative of the higher terms on all p^2 elementary matrices.
        # Use both sides of H and keep degrees p through 2p-1 as well.
        higher = []
        for i, j in pairs:
            row = []
            for a, b in pairs:
                row.append(sum(powers[u][i][a]*powers[v][b][j]*series[1+u+v]
                               for u in idx for v in idx if u+v) % p)
            higher.append(row)
        for h1, r in product(idx, repeat=2):
            n = lin(r-h1, x, -1, tail, p)
            a0 = lin(1, constant, 1, n, p)
            moment = lin(1, lin(1, a0, h1, x, p), 1, tail, p)
            check([moment[j][i] for i, j in pairs] ==
                  [(c*u-r*v) % p for u, v in zip(de[0], de[1])], "leg functional")
            jac = [[((r-h1)*int(i == j)-higher[i][j]) % p for j in range(p*p)]
                   for i in range(p*p)]
            if r == h1:
                check(rank(jac, p) < p*p, "singular derivative")
                check(rank(n, p) < p-1, "nonregular input")
                bad += 1
            else:
                check(rank(jac, p) == p*p, "Jacobian", trial, h1, r)
                check(rank(n, p) == p-1 and mul(n, x, p) == mul(x, n, p), "input")
                good += 1
        check((c*p) % p == 0 and c % p != 0, "diagonal and ordered motion")
    print(f"p={p}: {p} eigenline tests, {good} invertible {p*p}-direction Jacobians, "
          f"{bad} excluded slopes detected, first two divisor derivatives matched")


if __name__ == "__main__":
    for n, p in ((6, 5), (7, 5), (7, 7), (8, 7)):
        root_test(n, p)
    for p in (5, 7):
        matrix_test(p)
