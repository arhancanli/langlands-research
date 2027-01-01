"""Independent exact controls for the tensor contact and residual image arguments."""

from functools import lru_cache
from itertools import accumulate, combinations_with_replacement, product
from math import gcd

if not __debug__:
    raise RuntimeError("Run without -O")


def prefixes(xs):
    return tuple(accumulate(xs, initial=0))


def direct(x, y):
    return prefixes(sorted(a + b for a in x for b in y))


def factors(n):
    """Two labels, any adjacent block averages, integer units of 1/48."""
    for h, g in product(combinations_with_replacement((0, 48, 96), n), repeat=2):
        mean = tuple((a + b) // 2 for a, b in zip(h, g))
        p = prefixes(mean)
        slopes = set()
        for mask in range(1 << (n - 1)):
            cuts = [0] + [i for i in range(1, n) if mask >> (i - 1) & 1] + [n]
            x = []
            for i, j in zip(cuts, cuts[1:]):
                size = j - i
                assert (p[j] - p[i]) % size == 0
                x.extend([(p[j] - p[i]) // size] * size)
            slopes.add(tuple(x))
        # Include examples with strictly increasing slopes and no interior contact.
        slopes.add(tuple((z + sum(mean) // n) // 2 for z in mean))
        for x in sorted(slopes):
            q = prefixes(x)
            assert q[-1] == p[-1] and all(z >= w for z, w in zip(q, p))
            yield h, g, x, {i for i in range(n + 1) if p[i] == q[i]}


@lru_cache(None)
def diagrams(n, m):
    result = []
    for t in combinations_with_replacement(range(m + 1), n):
        rows = t[::-1]
        cols = tuple(sum(w > j for w in rows) for j in range(m))
        inside = [(i, w - 1) for i, w in enumerate(rows) if w]
        outside = [(i, w) for i, w in enumerate(rows) if w < m]
        result.append((sum(rows), set(cols), set(rows), inside, outside))
    return result


@lru_cache(None)
def best(h, b):
    # Compute using the boundary exchange condition only.
    def allowed(inside, outside):
        return not inside or not outside or (
            max(h[i] + b[j] for i, j in inside) <= min(h[i] + b[j] for i, j in outside)
        )
    return {i for i, (*_, inner, outer) in enumerate(diagrams(len(h), len(b)))
            if allowed(inner, outer)}


@lru_cache(None)
def hodge(h, g, b, c):
    return tuple(a + v for a, v in zip(direct(h, b), direct(g, c)))


def polygons(n, m):
    ds = diagrams(n, m)
    cases = contacts = narrow = equal = separate = 0
    left, right = list(factors(n)), list(factors(m))
    for (h, g, x, s), (b, c, y, t) in product(left, right):
        cases += 1
        raw = set()
        for d, (u, v) in enumerate(zip(direct(x, y), hodge(h, g, b, c))):
            assert 2 * u >= v
            if 2 * u == v:
                raw.add(d)
        contacts += len(raw) - 2

        def ranks(available):
            return {ds[i][0] for i in available if ds[i][1] <= s and ds[i][2] <= t}

        a, z = best(h, b), best(g, c)
        assert ranks(a & z) == raw
        if ranks(a) & ranks(z) != raw:
            separate += 1
        if t == {0, m}:
            narrow += 1
            predicted = {0, n * m}
            for i in s - {0, n}:
                margin = min(h[i] - h[i-1] - (b[-1] - b[0]),
                             g[i] - g[i-1] - (c[-1] - c[0]))
                if margin >= 0:
                    predicted.add(i * m)
                if margin == 0:
                    equal += 1
            assert raw == predicted
    assert all(v > 0 for v in (contacts, narrow, equal, separate))
    print(f"{n} x {m}: {cases} pairs, {contacts} interior contacts, "
          f"{narrow} width tests, {equal} exact boundaries, "
          f"{separate} failures with separate diagrams")
    return cases * (n * m + 1)


def examples():
    # At d=2 the two optimal two-cell diagrams disagree.
    h, g = (0, 1), (0, 3)
    assert direct((0, 2), (0, 2))[2] == 2
    assert hodge(h, g, g, h)[2] == 2  # twice the averaged Hodge value
    assert {diagrams(2, 2)[i][0] for i in best(h, g) & best(g, h)} == {0, 1, 3, 4}

    # At the boundary, both orders at the tie are legitimate. One wider
    # label suffices to eliminate the contact, even if the other is narrower.
    a = (0, 6)
    for width in range(1, 9):
        b, c = (-width, width), (-1, 1)
        assert (2 * direct(a, (0, 0))[2] == hodge(a, a, b, c)[2]) == (width <= 3)

# Characteristic two, rank divisible by the characteristic. Use the
# polynomial basis F_2[X]/(X^12 + X^6 + X^4 + X + 1). The complete
# nonzero power orbit below checks both the field and the generator.
order = 4095


def tables():
    z, powers = 1, []
    for _ in range(order):
        powers.append(z)
        z = (z << 1) ^ (0x1053 if z & 2048 else 0)
    assert z == 1 and set(powers) == set(range(1, order + 1))
    logs = [None] * (order + 1)
    for i, a in enumerate(powers):
        logs[a] = i
    return powers * 2, logs


exp, log = tables()


def mul(x, y):
    return exp[log[x] + log[y]] if x and y else 0


def roots(n):
    assert order % n == 0
    return exp[:order:order // n]


def scale(a, p):
    return tuple(mul(a, z) for z in p)


def identity(n):
    return tuple(int(i == j) for i in range(n) for j in range(n))


def add(a, b):
    return tuple(u ^ v for u, v in zip(a, b, strict=True))


def kron(a, n, b, m):
    return tuple(mul(a[i*n+j], b[u*m+v])
                 for i, u, j, v in product(range(n), range(m), range(n), range(m)))


def basis(vectors):
    pivots = {}
    independent = []
    for original in vectors:
        v = original
        for i, w in pivots.items():
            if v[i]:
                v = add(v, scale(v[i], w))
        if any(v):
            j = next(i for i, z in enumerate(v) if z)
            pivots[j] = scale(exp[order - log[v[j]]], v)
            independent.append(original)
    return independent


def first_factor():
    # All regular semisimple elements of SL_2(F_4) and both projectors.
    seen, projectors, spectra = 0, [], set()
    for a, b, c, d in product([0] + roots(3), repeat=4):
        if mul(a, d) ^ mul(b, c) != 1:
            continue
        seen += 1
        trace = a ^ d
        if not trace:
            continue
        x, y = sorted(z for z in set(roots(3) + roots(5))
                      if mul(z, z ^ trace) == 1)
        spectra.add((x, y))
        for other in (x, y):
            projectors.append(scale(exp[order - log[trace]], (a ^ other, b, c, d ^ other)))
    assert seen == 60 and len(projectors) == 88 and len(spectra) == 3
    return basis(projectors), spectra


def cyclic_projectors(d, s):
    # A acts by A f(i) = d[i] f(i+s). For s != 0 use the
    # geometric sum in A/lambda. The odd integer m equals 1 in F_2.
    m = len(d)
    one = identity(m)

    def apply(v):
        return tuple(mul(d[i], v[((i+s) % m)*m + j])
                     for i in range(m) for j in range(m))

    if s:
        t = sum(log[x] for x in d) % order
        assert t % m == 0
        lambdas = [exp[t // m + i * (order // m)] for i in range(m)]
    else:
        lambdas = d
    assert len(set(lambdas)) == m
    total = (0,) * (m*m)
    pieces = []
    for i, z in enumerate(lambdas):
        if s:
            p = one
            for _ in range(1, m):
                p = add(one, scale(exp[order - log[z]], apply(p)))
        else:
            p = tuple(int(j == i * (m+1)) for j in range(m*m))
        assert any(p) and apply(p) == scale(z, p)
        total = add(total, p)
        pieces.append(p)
    assert total == one
    return pieces, lambdas


def matrices():
    left, spectra = first_factor()
    assert len(left) == 4
    m, a = 7, 13
    assert gcd(60, m * a**m) == 1
    base, spare = roots(a)[:m], roots(a)[m]
    right = []
    tests = 0
    for i in range(-1, m):
        d = base.copy()
        if i >= 0:
            d[i] = spare
        for s in range(m):
            proj, lambdas = cyclic_projectors(d, s)
            right.extend(proj)
            for pair in spectra:
                assert len({mul(x, y) for x, y in product(pair, lambdas)}) == 2*m
                tests += 1
    right = basis(right)
    assert len(right) == m*m
    combined = basis(kron(p, 2, q, m) for p, q in product(left, right))
    assert len(combined) == (2*m)**2
    # An overlapping order can cause a repeated product eigenvalue.
    z = roots(3)[1]
    assert len({mul(x, y) for x, y in product((1, z), repeat=2)}) == 3
    print(f"SL(2,4) and weighted shifts: {tests} simple product spectra, "
          f"projector span dimensions {len(left)}, {len(right)}, {len(combined)}")


def auxiliary():
    # In the swap coset of the two tensor factors in characteristic 2
    # every matrix has even order. Take (diag(d) tensor 1) times swap.
    # The fixed basis vectors have eigenvalue d[i]. A pair i<j contributes
    # a double root, the unique square root of d[i]d[j].
    from collections import Counter

    w = roots(3)[1]
    d = [1] * 3 + [w] * 3
    multiplicities = Counter(d)
    for i in range(len(d)):
        for j in range(i):
            z = exp[(log[mul(d[i], d[j])] * 2048) % order]
            assert mul(z, z) == mul(d[i], d[j])
            multiplicities[z] += 2
    assert sorted(multiplicities.values()) == [9, 9, 18]
    trace = 0
    for a in d:
        trace ^= a
    assert trace != 0
    # Determinants on the permitted cyclic character groups, in exponents.
    for s in range(1, 11):
        t = 2**s
        assert len({(9*i) % t for i in range(t)}) == t
        assert len({(18*i) % t for i in range(t)}) == t // 2
    print("Swap coset: multiplicities 9, 9, 18. Block determinant onto for rank 9.")


if __name__ == "__main__":
    examples()
    total = sum(polygons(n, m) for n, m in [(2, 2), (3, 2), (2, 4), (3, 3)])
    print(total, "ordinate comparisons including endpoints")
    matrices()
    auxiliary()
