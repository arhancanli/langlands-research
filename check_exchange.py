"""A finite simple quotient model and exact checks on ordered replacements.

The finite projective group has outer automorphisms. The quotient labels here
use the full automorphism group. The argument in exchange.tex uses algebraic
automorphisms over an algebraically closed field of characteristic zero.
"""
from collections import Counter
from itertools import product, combinations
from math import comb


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return ((a*e + b*g) % 5, (a*f+b*h) % 5,
            (c*e+d*g) % 5, (c*f+d*h) % 5)


def det(x):
    a, b, c, d = x
    return (a*d-b*c) % 5


def inv(x):
    a, b, c, d = x
    return tuple(t*pow(det(x), -1, 5) % 5 for t in (d, -b, -c, a))


def neg(x):
    return tuple(-a % 5 for a in x)


def generate(table, identity, generators):
    seen, queue = {identity}, [identity]
    for i in queue:
        for g in generators:
            y = table[i][g]
            if y not in seen:
                seen.add(y)
                queue.append(y)
    return len(seen)


def joint(table, identity, s, t):
    seen, queue = {(identity, identity)}, [(identity, identity)]
    gens = tuple(zip(s, t))
    for i, j in queue:
        for g, h in gens:
            y = table[i][g], table[j][h]
            if y not in seen:
                seen.add(y)
                queue.append(y)
    return len(seen)


def rank_one():
    gl = [x for x in product(range(5), repeat=4) if det(x)]
    mats = [x for x in gl if det(x) == 1]
    index = {x: i for i, x in enumerate(mats)}
    table = [[index[mul(x, y)] for y in mats] for x in mats]
    one = index[(1, 0, 0, 1)]
    minus = [index[neg(x)] for x in mats]
    proj = [min(i, j) for i, j in enumerate(minus)]
    projective = sorted(set(proj))
    assert len(mats) == 120 and len(projective) == 60

    def conjugators(group):
        return sorted({tuple(proj[index[mul(mul(g, x), inv(g))]] for x in mats)
                       for g in group})

    full = conjugators(gl)
    inner = conjugators(mats)
    assert len(full) == 120 and len(inner) == 60
    reps, inner_reps = set(), set()
    total = 0
    for a, b in product(projective, repeat=2):
        if generate(table, one, (a, b)) < 120:
            continue
        total += 1
        reps.add(min((c[a], c[b]) for c in full))
        inner_reps.add(min((c[a], c[b]) for c in inner))
    assert total == 2280 and len(reps) == 19 and len(inner_reps) == 38
    print("SL2(5) projective generating pairs", total, "inner labels", len(inner_reps),
          "full labels", len(reps))
    # Different quotient labels have independent joint images.
    independent = Counter(joint(table, one, x, y) for x, y in combinations(sorted(reps), 2))
    assert independent == {14400: comb(19, 2)}
    # Four sign choices on two generators, one projective quotient.
    correlated = Counter()
    for a, b in sorted(reps):
        for x, y in product((a, minus[a]), (b, minus[b])):
            assert generate(table, one, (x, y)) == 120
            correlated[joint(table, one, (a, b), (x, y))] += 1
    assert correlated == {120: 19, 240: 57}
    # A control using two distinct inner labels related by an outer automorphism.
    outer = next(c for c in full if c not in inner)
    a, b = min(reps)
    image = outer[a], outer[b]
    assert image not in {(c[a], c[b]) for c in inner}
    assert joint(table, one, (a, b), image) < 14400
    print("independent", sorted(independent.items()), "same projective label",
          sorted(correlated.items()), "outer automorphism control passed")
    return len(reps)


def packing(r, d):
    # Model the target as a product of r copies. A blank denotes one
    # coordinate in which a commuting factor will be replaced.
    labels = set(range(d))
    sources, trials, maxfiber = Counter(), Counter(), Counter()
    outputs = {k: Counter() for k in range(1, r+1)}
    recovered = set()
    for a in product(range(-1, d), repeat=r):
        holes = tuple(i for i, v in enumerate(a) if v == -1)
        k = len(holes)
        if not k:
            continue
        sources[k] += 1
        choices = sorted(labels.difference(a))
        for mark in combinations(choices, k):
            b = list(a)
            for i, v in zip(holes, mark):
                b[i] = v
            b = tuple(b)
            assert tuple(-1 if i in mark else i for i in b) == a
            assert (b, mark) not in recovered
            recovered.add((b, mark))
            outputs[k][b] += 1
            trials[k] += 1
    for k in range(1, r+1):
        assert sources[k] == comb(r, k)*d**(r-k)
        maxfiber[k] = max(outputs[k].values(), default=0)
        assert maxfiber[k] <= comb(r, k)
        assert (sources[k]*comb(max(0, d-r+k), k) <= trials[k]
                <= len(outputs[k])*comb(r, k))
    assert sources[1]*(d+1) <= r*(sources[1]+d**r)
    assert maxfiber[1] > 1  # forgetting the marked label loses injectivity
    print("rank", r, "labels", d, "successful replacements", len(recovered),
          "largest fibers", [maxfiber[k] for k in range(1, r+1)])


if __name__ == "__main__":
    D = rank_one()
    for r, d in [(2, D), (3, D), (4, 8), (6, 5)]:
        packing(r, d)
