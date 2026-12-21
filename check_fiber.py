"""Exact finite controls for the weight, centralizer and fixed-space bounds."""
from collections import Counter
from itertools import product
from math import gcd


def nullity(rows):
    # Sparse elimination over Q, using only integer operations.
    basis = {}
    for original in rows:
        row = original.copy()
        while row:
            j = min(row)
            if j not in basis:
                basis[j] = row
                break
            ref = basis[j]
            row = {i: ref[j] * row.get(i, 0) - row[j] * ref.get(i, 0)
                   for i in row.keys() | ref.keys()}
            scale = gcd(*row.values())
            row = {i: x // scale for i, x in row.items() if x}
    return len(rows) - len(basis)


def jordan_pair(a, b, t):
    # (unipotent Jordan of size a) tensor (one b-block of eigenvalue t), minus I.
    rows = []
    for i, j in product(range(a), range(b)):
        row = {}
        for l, c in ((i, 1), (i+1, 1)):
            for k, d in ((j, t), (j+1, 1)):
                if l < a and k < b:
                    val = c*d - int(l == i and k == j)
                    if val:
                        row[l*b+k] = val
        rows.append(row)
    return nullity(rows)


def twist():
    strict = 0
    n = 0
    for a, b, t in product(range(1, 18), range(1, 18), (-1, 1, 2)):
        twisted = jordan_pair(a, b, t)
        untwisted = a * int(t == 1)
        assert twisted == min(a, b) * int(t == 1)
        assert twisted <= untwisted
        strict += int(twisted < untwisted)
        n += 1
    # Without the isotypic tensor condition, commuting operators do not suffice.
    # F = [[1,1],[0,1]], u = F^-1. Then Fu - I = 0.
    assert nullity([{1: 1}, {}]) == 1 < nullity([{}, {}])
    print(f"{n} Jordan tensors over Q, {strict} strict drops. Commuting-only control rejected.")


def weights(d):
    return range(1-d, d, 2)


def strings():
    for d, e in product(range(1, 91), repeat=2):
        minus_one = sum((-1-x) in weights(e) for x in weights(d))
        assert minus_one == (d+e) % 2 * min(d, e)
        assert sum(x > 0 for x in weights(d)) == d // 2
    print("8100 ordered pairs of strings, lengths 1 through 90.")


def classical():
    # Two orthogonal labels and two symplectic labels, each with three lengths.
    choices = [(i, 2*j - i % 2) for i in range(4) for j in range(1, 4)]
    repeated = even = 0
    for mask in range(1, 1 << len(choices)):
        active = [v for t, v in enumerate(choices) if mask & (1 << t)]
        profile = Counter((i, w) for i, d in active for w in weights(d))
        assert all(profile[i, -w] == m for (i, w), m in profile.items())
        # Read off rank from the isotypic decomposition after specialization.
        r = sum(m for (_, w), m in profile.items() if w > 0)
        r += sum(m//2 for (_, w), m in profile.items() if w == 0)
        counts = Counter(i for i, d in active if d % 2)
        assert r == sum(d//2 for _, d in active) + sum(c//2 for c in counts.values())
        repeated += int(max(profile.values()) > 1)
        # Use the entire tensor character by unordered pair of labels.
        terms = Counter()
        for (i, w), m in profile.items():
            for j in range(i+1, 4):
                terms[i, j] += m * profile[j, -1-w]
        check = Counter()
        for i, d in active:
            for j, e in active:
                if i < j and (d-e) % 2:
                    check[i, j] += min(d, e)
        assert +terms == check, (terms,check)
        if len({d % 2 for _, d in active}) == 1:
            even += 1
            assert not any(terms.values())
    print(f"4095 nonempty systems, {repeated} with multiplicities, {even} even orbits including zero.")


if __name__ == "__main__":
    twist()
    strings()
    classical()
