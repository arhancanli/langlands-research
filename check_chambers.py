"""Direct order-product tests for the discrete multiplicity calculation.

Only the standard library is used. The calculation enumerates chambers and
uses exact integer row reduction over Q. It never contracts a vertex.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd


def lower(lengths, adjacency):
    a = [0]*len(lengths)
    for i in sorted(range(len(a)), key=lengths.__getitem__):
        values = [a[j] for j in adjacency[i] if lengths[j] < lengths[i]]
        a[i] = max(values)+1 if values else lengths[i] % 2
    return tuple(a)


def cusp(a, adjacency):
    return all(t <= 1 or any(a[j] == t-1 for j in adjacency[i])
               for i, t in enumerate(a))


def strict(lengths, a, adjacency):
    return all(a[i] > a[j] for i in range(len(a)) for j in adjacency[i]
               if lengths[i] > lengths[j])


def graphs(d):
    edges = [(i, j) for i, j in combinations(range(len(d)), 2) if (d[i]-d[j])%2]
    for bits in product([False, True], repeat=len(edges)):
        adj = [[] for _ in d]
        for (i, j), keep in zip(edges, bits):
            if keep:
                adj[i].append(j)
                adj[j].append(i)
        yield adj


def cutoffs(d):
    return product(*(range(t%2, t+1, 2) for t in d))


def graph(d, a, adj, b):
    # Direct list of local factors. Vertex 0 is the fixed zero coordinate.
    vertices = [None]+[(i, h) for i, t in enumerate(d) for h in range(a[i]+1, t, 2)]
    out = Counter()
    for n, (i, h) in enumerate(vertices[1:], 1):
        if h == a[i]+1:
            out[n, 0] += 1
        for j in adj[i]:
            if a[j] == h:
                out[0, n] += b
        for m, (j, k) in enumerate(vertices[1:], 1):
            if i == j and h == k+2:
                out[n, m] += 1
            if j in adj[i] and k == h+1:
                out[n, m] += b
    return len(vertices)-1, tuple(sorted((i, j, n) for (i, j), n in out.items()))


def minimal(powers):
    kept = []
    for p in sorted(powers, key=lambda v: (sum(v), v)):
        if not any(all(a <= b for a, b in zip(k, p)) for k in kept):
            kept.append(p)
    return kept


def generators(n, arrows):
    all_powers, bad = set(), set()
    for word in permutations(range(n+1)):
        pos = {i: j for j, i in enumerate(word)}
        exps = tuple(b if pos[i] > pos[j] else 0 for i, j, b in arrows)
        all_powers.add(exps)
        if word[-1] != 0:
            bad.add(exps)
    # Keep opposing arrows as separate generators of linear factors.
    # Only literal divisibility is used for this pruning.
    return minimal(all_powers), minimal(bad)


def expand(arrows, powers):
    ans = {(): 1}
    for (i, j, _), b in zip(arrows, powers):
        for _ in range(b):
            new = Counter()
            for key, c in ans.items():
                if i:
                    new[tuple(sorted(key+(i,)))] += c
                if j:
                    new[tuple(sorted(key+(j,)))] -= c
            ans = {k: c for k, c in new.items() if c}
    return ans


def mul(f, term):
    return {tuple(sorted(k+term)): c for k, c in f.items()}


def primitive(f):
    g = gcd(*f.values())
    return {i: v//g for i, v in f.items() if v} if g else {}


def insert(rows, f):
    # Each row has a distinct leading monomial. No field reductions.
    while f:
        m = max(f)
        if m not in rows:
            rows[m] = primitive(f)
            return True
        g = rows[m]
        f = primitive({k: f.get(k, 0)*g[m]-g.get(k, 0)*f[m]
                       for k in f.keys() | g.keys()})
    return False


@lru_cache(None)
def direct(n, arrows):
    all_powers, bad = generators(n, arrows)
    need = [p for p in all_powers if p not in bad]
    if not need:
        return 0
    # Check homogeneous classes against all multiples of the excluded
    # generators. Also check that all variables kill each surviving class.
    degrees = sorted({s for p in need for s in (sum(p), sum(p)+1)})
    dimension = 0
    for d in degrees:
        rows = {}
        for p in bad:
            if sum(p) > d:
                continue
            f = expand(arrows, p)
            for term in combinations_with_replacement(range(1, n+1), d-sum(p)):
                insert(rows, mul(f, term))
        for p in need:
            if sum(p) == d-1:
                for i in range(1, n+1):
                    assert not insert(rows, mul(expand(arrows, p), (i,))), (arrows, p, i)
        for p in need:
            if sum(p) == d:
                dimension += insert(rows, expand(arrows, p))
    return dimension


def test():
    configurations = compared = candidates = 0
    for size in range(1, 5):
        for d in combinations_with_replacement(range(1, 8), size):
            for adj in graphs(d):
                expected = lower(d, adj)
                winners = []
                for a in cutoffs(d):
                    if not cusp(a, adj):
                        continue
                    candidates += 1
                    passes = strict(d, a, adj)
                    if passes:
                        winners.append(a)
                    n = sum(d[i]-a[i] for i in range(size))//2
                    if n <= 5 and sum(d) <= 14:
                        # Restrict to small dense cases for the polynomial test.
                        for b in ([2, 4] if n <= 3 and size <= 4 else [2]):
                            ar = graph(d, a, adj, b)
                            if sum(k for _, _, k in ar[1]) > 16:
                                continue
                            actual = direct(*ar)
                            assert actual == passes, (d, a, adj, ar, actual, passes)
                            compared += 1
                assert winners == [expected], (d, adj, expected, winners)
                configurations += 1
    print(f"Distinct-label configurations: {configurations}, cuspidal truncations: {candidates}")
    print(f"Direct chamber and exact homogeneous ideal comparisons: {compared}")
    print(f"Distinct polynomial problems solved: {direct.cache_info().currsize}")
    # A change of cuspidal support at the very first central zero.
    for b in (0, 2, 4, 6, 8):
        links = [[1], [0]] if b else [[], []]
        d = (4, 3)
        contrib = [a for a in cutoffs(d) if cusp(a, links)
                   and direct(*graph(d, a, links, b))]
        assert contrib == ([(2, 1)] if b else [(0, 1)])
        print(f"R[4]+S[3], central order {b}: unique seed {contrib[0]}")


if __name__ == "__main__":
    test()
