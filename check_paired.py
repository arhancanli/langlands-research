"""Checks for ordered level, trace rigidity and joint augmentation."""
from collections import Counter, deque
from itertools import product


def rank(rows, p):
    pivots = {}
    for row in rows:
        r = [x % p for x in row]
        while any(r):
            i = next(i for i, a in enumerate(r) if a)
            if i not in pivots:
                u = pow(r[i], -1, p)
                pivots[i] = [(x*u) % p for x in r]
                break
            r = [(x-r[i]*y) % p for x, y in zip(r, pivots[i])]
    return len(pivots)


def mul(x, y, q, n=2):
    return tuple(sum(x[n*i+k]*y[n*k+j] for k in range(n)) % q
                 for i in range(n) for j in range(n))


def simple(q):
    # Right U cosets of GL2(F_q), q prime. Each column is integral.
    def u(a):
        return (1, a, 0, 1)

    def prod(x, y):
        return mul(x, y, q)

    w = (0, 1, 1, 0)
    coset = {}
    for g in product(range(q), repeat=4):
        if g in coset or (g[0]*g[3]-g[1]*g[2]) % q == 0:
            continue
        for a in range(q):
            coset[prod(g, u(a))] = g
    reps = sorted(set(coset.values()))
    assert len(reps) == (q-1)**2*(q+1)
    steps = [prod(u(a), w) for a in range(q)]
    adj = {g: Counter(coset[prod(g, t)] for t in steps) for g in reps}
    for g in reps:
        for a in range(q):
            assert Counter(coset[prod(prod(g, u(a)), t)] for t in steps) == adj[g]
        square = Counter()
        for x, c in adj[g].items():
            for y, d in adj[x].items():
                square[y] += c*d
        expected = Counter({g: q})
        for b in range(1, q):
            h = (-pow(b, -1, q) % q, 0, 0, b)
            expected.update(adj[coset[prod(g, h)]])
        assert expected == square
    ranks = {p: rank(([adj[g][y] for y in reps] for g in reps), p)
             for p in (2, 3, 5, 7)}
    assert all((r == len(reps)) == (p != q) for p, r in ranks.items())
    print("PASS GL2/U", q, len(reps), "cosets, square and ranks", ranks)


def trace_tangents(n, p, order):
    # The cycle permutation and an elementary transvection generate this group.
    # Assign arbitrary first derivatives on both and propagate along a word tree.
    # Relations from every directed edge test well-definedness on the group.
    size = n*n
    I = tuple(int(i == j) for i in range(n) for j in range(n))
    cyc = tuple(int(j == (i+1) % n) for i in range(n) for j in range(n))
    gen = (cyc, I[:1]+(1,)+I[2:])
    zero = (0,)*size
    basis = [zero[:i]+(1,)+zero[i+1:] for i in range(size)]
    diffs = {s: [e if a == s else zero for a in gen for e in basis] for s in gen}

    def times(A, B):
        return mul(A, B, p, n)

    def add(A, B):
        return tuple((a+b) % p for a, b in zip(A, B))

    d = {I: [zero]*(2*size)}
    edges = []
    queue = deque([I])
    while queue:
        g = queue.popleft()
        for s in gen:
            x = times(g, s)
            trial = [add(times(a, s), times(g, b)) for a, b in zip(d[g], diffs[s])]
            if x not in d:
                d[x] = trial
                queue.append(x)
            else:
                edges.extend([[(a[i]-b[i]) % p for a, b in zip(trial, d[x])]
                              for i in range(size)])
    assert len(d) == order and rank(d.keys(), p) == size
    trace = [[sum(a[::n+1]) % p for a in v] for v in d.values()]
    inner = [[(x-y) % p for s in gen for x, y in zip(times(e, s), times(s, e))]
             for e in basis]
    assert all(sum(x*y for x, y in zip(u,v)) % p == 0
               for u in inner for v in edges+trace)
    dim = 2*size-rank(edges+trace, p)
    assert dim == rank(inner, p) == size-1
    print("PASS n,p", n, p, "group order", order, "trace-fixed tangent = inner, dim", dim)


def fixed_lifts(p):
    rows = list(product(range(p), repeat=3))
    counts = Counter()
    for a, b in product(rows, repeat=2):
        if rank([a, b], p) < 2:
            continue
        for u, v in product(range(p), repeat=2):
            if u or v:
                c = tuple((u*x+v*y) % p for x, y in zip(a, b))
                counts[(u, v, c)] += 1
    assert len(counts) == (p**2-1)*(p**3-1)
    assert set(counts.values()) == {p**3-p}
    assert not any(rank([[x], [y]], p) == 2 for x,y in product(range(p), repeat=2))
    print("PASS fixed augmentation", p, len(counts), "pairs,", p**3-p, "lifts per pair")


def reducible():
    # For C_p with trivial reduction, g -> 1 + eps E12 has the same
    # traces as the constant representation on every element.
    for p in (2, 3, 5):
        x = [(0, i, 0, 0) for i in range(p)]
        for i, j in product(range(p), repeat=2):
            assert x[(i+j) % p] == tuple((a+b) % p for a,b in zip(x[i], x[j]))
        assert all(a[0]+a[3] == 0 for a in x) and x[0] != x[1]
        # Conjugation fixes the identity, so the lifts are inequivalent.
    print("PASS trace counterexample with reducible reduction at 2, 3 and 5")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for q in (2, 3, 5, 7):
        simple(q)
    for n, p, order in ((2, 2, 6), (2, 3, 48), (3, 2, 168), (2, 5, 240)):
        trace_tangents(n, p, order)
    for p in (2, 3, 5):
        fixed_lifts(p)
    reducible()
