"""Independent finite controls for the cubic transfer calculation."""
from itertools import combinations, permutations
from math import prod

G = frozenset(permutations(range(3)))
e = (0, 1, 2)
a = (1, 2, 0)
b = (0, 2, 1)


def mul(g, h):
    return tuple(g[i] for i in h)


def inv(g):
    return tuple(g.index(i) for i in e)


def conj(g, h):
    return mul(g, mul(h, inv(g)))


def subsets(s):
    return (frozenset(c) for j in range(len(s) + 1) for c in combinations(s, j))


def cosets(group, subgroup):
    return {frozenset(mul(g, h) for h in subgroup) for g in group}


def cycles(g):
    todo = set(e)
    while todo:
        i = min(todo)
        d = 0
        while i in todo:
            todo.remove(i)
            i = g[i]
            d += 1
        yield d


def sign(g):
    return prod((-1)**(d-1) for d in cycles(g))


def std(g):
    return sum(i == g[i] for i in e) - 1


def one(g):
    return 1


def induced(J, chi, g):
    total = 0
    for x in G:
        h = conj(x, g)
        if h in J:
            total += chi(h)
    assert total % len(J) == 0
    return total // len(J)


def dot(x, y):
    assert len(x) == len(y)
    return sum(i*j for i, j in zip(x, y))


def transpose(M):
    assert all(len(r) == len(M[0]) for r in M)
    return list(map(list, zip(*M)))


def multiply(M, N):
    return [[dot(x, y) for y in transpose(N)] for x in M]


def gram_minus_one(M):
    gram = multiply(M, transpose(M))
    return [[v - int(i == j) for j, v in enumerate(r)] for i, r in enumerate(gram)]


def law(P, S):
    n = len(P)
    I = [[int(i == j) for j in range(n)] for i in range(n)]
    assert multiply(S, S) == I
    assert multiply(S, P) == P
    assert multiply(P, P) == [[I[i][j]+S[i][j]+P[i][j] for j in range(n)]
                               for i in range(n)]
    assert all(x >= 0 for r in P for x in r)


def analyse(T):
    # Over the ground field use characters of T. Over the cubic field
    # take one block for each H-orbit of cosets in G/T.
    if T == G:
        chars = [one, sign, std]
    elif T == A:
        # 1, z, z^2 all have the same rank and restriction to H intersect A.
        chars = [one, one, one]
    elif len(T) == 2:
        chars = [one, sign]
    else:
        chars = [one]
    columns = []
    y = []
    swap = []
    rest = cosets(G, T)
    while rest:
        c = min(rest, key=lambda s: (frozenset(mul(b, x) for x in s) != s, sorted(s)))
        other = frozenset(mul(b, x) for x in c)
        orbit = {c, other}
        rest -= orbit
        x = min(c)
        J = frozenset(h for h in H if conj(inv(x), h) in T)
        assert len(J) * len(orbit) == 2
        if J == H:
            swap.extend([len(y)+1, len(y)])
        else:
            swap.append(len(y))
        for z in ([one, sign] if J == H else [one]):
            y.append(len(orbit))
            col = []
            for f in chars:
                val = sum(f(conj(inv(x), h))*z(h) for h in J)
                assert val % len(J) == 0
                col.append(val // len(J))
            columns.append(col)
    ranks = [f(e)*(6//len(T)) for f in chars]
    M = transpose(columns)
    assert [dot(row, y) for row in M] == ranks
    assert [dot(col, ranks) for col in columns] == [3*t for t in y]
    assert M == expected[len(T)]
    S = [[int(j == (1-i if i < 2 and len(T) % 2 == 0 else i))
          for j in range(len(M))] for i in range(len(M))]
    D = [[int(j == t) for j in range(len(y))] for t in swap]
    assert multiply(S, M) == multiply(M, D)
    law(gram_minus_one(M), S)
    law(gram_minus_one(columns), D)
    return M


A = frozenset((e, a, mul(a, a)))
H = frozenset((e, b))
subgroups = [J for J in subsets(G)
             if e in J and all(mul(x, y) in J for x in J for y in J)]
assert len(subgroups) == 6
assert all(mul(x, inv(x)) == e for x in G)
assert mul(b, mul(a, b)) == inv(a)
assert all(induced(H, one, g) == 1 + std(g) for g in G)
assert all(induced(H, sign, g) == sign(g) + std(g) for g in G)
assert all(std(g)**2 == 1 + sign(g) + std(g) for g in G)
# Twice the character of either cubic induction, via the sum of the
# two nontrivial cubic characters. The two inductions are conjugate.
assert all(induced(A, lambda h: 2 if h == e else -1, g) == 2*std(g) for g in G)
for J in subgroups:
    # Compare J-orbits on the three embeddings with all stabilizer indices.
    seen = []
    for c in cosets(G, H):
        orbit = {frozenset(mul(g, h) for h in c) for g in J}
        if orbit not in seen:
            seen.append(orbit)
            x = min(c)
            K = {g for g in J if conj(inv(x), g) in H}
            assert len(orbit)*len(K) == len(J)
    assert sum(map(len, seen)) == 3
print('PASS 6 subgroups, orbit indices, induction of characters, tensor square')
expected = {1: [[1,1,1]], 2: [[1,0,1],[0,1,1]],
            3: [[1],[1],[1]], 6: [[1,0],[0,1],[1,1]]}
for J in sorted(subgroups, key=len):
    table = analyse(J)
    if J in (H, A, G) or len(J) == 1:
        print('PASS stabilizer order', len(J), 'restriction rows', table)
for n in range(1, 100001):
    assert 7*(n//2) < 4*n
    assert 4*(3*n//2) < 7*n
    assert 3*(n//2)//2 < n
    assert 7*(n//3) < 4*n < 7*n
print('PASS costs at every extremal test rank for inputs 1 through 100000')
print('Finite controls only. No analytic continuation or automorphy is tested.')
