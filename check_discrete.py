"""Exact finite tests for the all-ranks spherical discrete identity.

Standard library. A label models an irreducible, the integer H is four
times the exponent in the standard system. We allow H odd and H = 0.
The comparison uses direct homogeneous polynomial ideals over Q and the
analytic reflection signs. No individual inducing class is prescribed.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from math import gcd, prod

RANK = dict(o=1, p=1, s=2, t=2, u=1, U=1)
KIND = dict(o=1, p=1, s=-1, t=-1, u=0, U=0)


def dual(i):
    return i if KIND[i] else i.swapcase()


def key(i, j):
    return min(''.join(sorted(p)) for p in ((i, j), (dual(i), dual(j))))


def cost(atom):
    i, h = atom
    return RANK[i]//2 if h == 0 and KIND[i] == -1 else RANK[i]


def string(i, d, form=-1):
    assert KIND[i] == form*(-1)**(d-1)
    return [(i, h) for h in range(2*(d-1), -1, -4)]


def elliptic(atoms, form):
    # Subtract weight multiplicities in each parity separately.
    counts = Counter(atoms)
    out = []
    for (i, h), n in counts.items():
        if KIND[i] == 0 or h % 2 or KIND[i] != form*(-1)**(h//2):
            return None
        if h >= 4 and counts[i, h-4] < n:
            return None
        diff = n - counts[i, h+4]
        if diff not in (0, 1):
            return None
        if diff:
            out.append((i, h//2+1))
    return tuple(sorted(out))


def passing(pairs, zeros):
    return all(d == 1 or any(e == d-1 and zeros.get(key(i, j), 0)
                             for j, e in pairs) for i, d in pairs)


@lru_cache(None)
def decompositions(atoms, form):
    possible = [(i, h//2+1) for i, h in sorted(set(atoms))
                if h % 2 == 0 and KIND[i] == form*(-1)**(h//2)]
    results = []
    for mask in range(1 << len(possible)):
        seed = tuple(p for n, p in enumerate(possible) if mask >> n & 1)
        rest = Counter(atoms)
        for i, d in seed:
            rest.subtract(string(i, d, form))
        if any(n < 0 for n in rest.values()):
            continue
        if any(rest[i, 0] % 2 for i in KIND if KIND[i] == form):
            continue
        for i in KIND:
            if KIND[i] == form:
                rest[i, 0] //= 2
        tags = tuple(sorted(rest.elements()))
        results.append((seed, tags))
    return results


def factors(tags, seed, zeros, form):
    # Expand the symmetric or exterior square of the entire specialized system, with
    # one distinct coordinate for each general linear block. Record the
    # signed pole order of each root using the unshifted L-quotients.
    n = len(tags)
    terms = []
    for r, (i, h) in enumerate(tags):
        v = tuple(int(s == r) for s in range(n))
        terms += [(i, h, v), (dual(i), -h, tuple(-a for a in v))]
    for i, d in seed:
        terms.extend((i, h, (0,)*n) for h in range(2-2*d, 2*d, 4))
    data = Counter()
    for x, (i, a, v) in enumerate(terms):
        for y in range(x+1):
            j, b, w = terms[y]
            h = a+b
            if h not in (-2, 4):
                continue
            line = tuple(s+t for s, t in zip(v, w))
            scale = gcd(*line)
            if not scale:
                continue
            if h == 4:
                power = int(KIND[i] == -form) if x == y else int(i == dual(j))
            elif x == y:
                power = zeros.get('sym'+key(i, i), zeros.get(key(i, i), 0)) \
                    if form < 0 else zeros.get('alt'+key(i, i), 0)
            else:
                power = zeros.get(key(i, j), 0)
            sign = 1 if next(a for a in line if a) > 0 else -1
            primitive = tuple(sign*s//scale for s in line)
            data[primitive] += power*sign
    return tuple(sorted((k if b > 0 else tuple(-a for a in k), abs(b))
                        for k, b in data.items() if b))


@lru_cache(None)
def chambers(n):
    return [(w, s, tuple(a*b for a, b in zip(v, s)))
            for v in permutations(range(1, n+1))
            for w in [sorted(range(n), key=lambda i: -v[i])]
            for s in product([-1, 1], repeat=n)]


@lru_cache(None)
def bad_mask(heights):
    mask = 0
    for r, (w, signs, _) in enumerate(chambers(len(heights))):
        total = 0
        for i in w:
            total += signs[i]*heights[i]
            if total >= 0:
                mask |= 1 << r
                break
    return mask


@lru_cache(None)
def positive(line):
    return sum(1 << r for r, (_, _, v) in enumerate(chambers(len(line)))
               if sum(a*b for a, b in zip(v, line)) > 0)


def generators(heights, arrows):
    # A bitset groups chambers producing the same wall product.
    bad = bad_mask(heights)
    groups = [(0, (1 << len(chambers(len(heights))))-1)]
    for i, (line, _) in enumerate(arrows):
        mask = positive(line)
        groups = [(new, subset) for bits, flags in groups
                  for new, subset in ((bits, flags & ~mask),
                                      (bits | 1 << i, flags & mask)) if subset]
    a, b = [], []
    for bits, flags in sorted(groups):
        if not any(m & bits == m for m in a):
            a.append(bits)
        if flags & bad and not any(m & bits == m for m in b):
            b.append(bits)
    return [m for m in a if m not in b], b


def expand(arrows, bits):
    ans = {(): 1}
    for r, (line, power) in enumerate(arrows):
        if not (bits >> r & 1):
            continue
        for _ in range(power):
            terms = Counter()
            for k, c in ans.items():
                for i, s in enumerate(line):
                    if s:
                        terms[tuple(sorted(k+(i,)))] += c*s
            ans = {k: c for k, c in terms.items() if c}
    return ans


def insert(rows, f):
    # Fraction-free row reduction over Q. Keep a sparse primitive pivot.
    while f:
        m = max(f)
        h = rows.get(m)
        if h is None or len(f) < len(h):
            d = gcd(*f.values())
            f = {k: v//d for k, v in f.items()}
            rows[m] = f
            if h is None:
                return True
            f, h = h, f
        a, b = f[m], h[m]
        if b == 1 or b == -1:
            c = a*b
            f = f.copy()
            for k, v in h.items():
                x = f.get(k, 0) - c*v
                if x:
                    f[k] = x
                else:
                    f.pop(k)
        else:
            d = gcd(a, b)
            a, b = a//d, b//d
            f = {k: z for k in f.keys() | h.keys()
                 if (z := b*f.get(k, 0) - h.get(k, 0)*a)}
    return False


def action(tags, seed, form):
    # Direct calculation of the stabilizer and its reflection character.
    return tuple((w, s, (-1)**(sum(w[i] > w[j] for j in range(len(w))
                                   for i in range(j)) +
                               sum(1 for (i, _), a in zip(tags, s)
                                   if a < 0 and (KIND[i] == -form or (i, 1) in seed))))
                 for w in permutations(range(len(tags))) if tuple(tags[i] for i in w) == tags
                 for s in product(*([1, -1] if h == 0 and KIND[i] else [1]
                                     for i, h in tags)))


def average(f, group):
    out = Counter()
    for w, s, sign in group:
        for k, c in f.items():
            out[tuple(sorted(w[i] for i in k))] += sign*c*prod(s[i] for i in k)
    return {k: c for k, c in out.items() if c}


def multiples(gens, n, d):
    for f in gens:
        diff = d-len(next(iter(f)))
        if diff < 0:
            continue
        for t in combinations_with_replacement(range(n), diff):
            yield {tuple(sorted(k+t)): v for k, v in f.items()}


@lru_cache(None)
def solve(heights, arrows, symmetry):
    if not heights:
        return (1, 1)
    admitted, removed = generators(heights, arrows)
    if not admitted:
        return (0, 0)
    need, bad = [[expand(arrows, b) for b in bb] for bb in (admitted, removed)]
    n = len(heights)
    first, last = min(len(next(iter(f))) for f in need), max(len(next(iter(f))) for f in need)
    raw, fixed = 0, 0
    basis = {}
    for d in range(min(first, min(len(next(iter(f))) for f in bad)), 51):
        rows = {}
        # Propagate the homogeneous ideal one degree at a time. Multiplying
        # a basis of the preceding piece by the variables spans all old
        # multiples, and new generators enter in their own degree.
        for f in bad:
            if len(next(iter(f))) == d:
                insert(rows, f)
        for f in sorted(basis.values(), key=len):
            for i in range(n):
                insert(rows, {tuple(sorted(k+(i,))): c for k, c in f.items()})
        basis = rows.copy()
        if d < first:
            continue
        whole = rows.copy()
        copies = 0
        for f in multiples(need, n, d):
            copies += insert(whole, f)
            fixed += insert(rows, average(f, symmetry))
        assert all(not insert(whole, f) for f in rows.values())
        raw += copies
        # All later pieces are generated by multiplying this piece.
        if copies == 0 and d >= last:
            assert fixed <= raw
            return (fixed, raw)
    raise AssertionError(('no termination certificate', heights, arrows))


def test_system(atoms, zeros, total, form=-1):
    atoms = tuple(sorted(atoms))
    target = elliptic(atoms, form)
    expect = int(target is not None)
    winners = []
    total["systems"] += 1
    total["elliptic"] += expect
    for seed, tags in decompositions(atoms, form):
        if not passing(seed, zeros):
            continue
        total["classes"] += 1
        heights = tuple(RANK[i]*h for i, h in tags)
        arrows = factors(tags, seed, zeros, form)
        group = action(tags, seed, form)
        found, raw = solve(heights, arrows, group)
        total["symmetries"] += int(len(group) > 1)
        total["changed"] += int(found != raw)
        if found:
            winners += [seed]*found
    assert len(winners) == expect, (atoms, zeros, winners, target)
    if expect:
        assert (winners == [target]) == passing(target, zeros)
    return winners


def tests():
    total = Counter()
    for labels, max_h, ceiling, orders in [
            ('os', range(0, 17, 2), 5, [0, 2, 4]),
            ('ops', range(0, 9, 2), 4, [0, 2]),
            ('osuU', range(7), 3, [0, 2])]:
        alphabet = [(i, h) for i in labels for h in max_h if h or i != 'U']
        for m in range(ceiling+1):
            for atoms in combinations_with_replacement(alphabet, m):
                if sum(map(cost, atoms)) > ceiling:
                    continue
                for b in orders:
                    z = {'os': b}
                    if labels == 'ops':
                        z['ps'] = 2-b
                    if 'u' in labels and b:
                        z.update({'oo': 2, 'ss': 4, 'symss': 2,
                                  key('u', 's'): 1, key('u', 'o'): 1,
                                  key('u', 'u'): 1, key('u', 'U'): 2})
                    test_system(atoms, z, total)
    print("Exhaustive finite grids:", dict(total))
    # Odd orthogonal dual. Here o is the trivial character. Zero-weight
    # orthogonal labels count singly and the remaining terms count in pairs.
    orth = Counter()
    alphabet = [(i, h) for i in 'osuU' for h in range(9) if h or i != 'U']
    for m in range(1, 6):
        for atoms in combinations_with_replacement(alphabet, m):
            dim = sum(RANK[i]*(1 if not h and KIND[i] == 1 else 2) for i, h in atoms)
            if dim > 9 or dim % 2 == 0:
                continue
            for z in [{}, {'os': 2}, {'os': 4, 'oo': 2, 'altss': 2,
                                     'ss': 4, key('u', 's'): 1, key('u', 'o'): 1}]:
                test_system(atoms, z, orth, form=1)
    print("Odd orthogonal dual:", dict(orth))
    print("Distinct homogeneous quotient calculations:", solve.cache_info().currsize)
    for pairs in [(('o', 4), ('o', 2), ('s', 1)),
                  (('o', 6), ('o', 4), ('o', 2)),
                  (('s', 3), ('s', 1), ('o', 2)),
                  (('o', 4), ('o', 2), ('s', 3), ('s', 1))]:
        atoms = sum((string(i, d) for i, d in pairs), [])
        for b in (0, 2, 4):
            result = test_system(atoms, {'os': b}, total)
            print(f"{pairs} order {b}, sole seed {result[0]}")
    print("All comparisons passed.")


if __name__ == '__main__':
    tests()
