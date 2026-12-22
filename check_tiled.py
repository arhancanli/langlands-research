"""Exact controls for interval tilings, polygon contacts and induction."""

from itertools import combinations, product
from math import gcd
from collections import Counter


def translate(row, a, shift, w):
    return tuple(sorted((x if a else w-x)+shift for x in row))


def greedy(row):
    """Use the orientation with smaller first gap whenever possible."""
    assert len(row) in (2, 3) and all(x < y for x, y in zip(row, row[1:]))
    span = row[-1]-row[0]
    gap = row[1]-row[0]
    pos = 0
    mask = 0
    visited = set()
    tiles = []
    start = gap <= span-gap or len(row) == 2
    while True:
        assert mask not in visited, row
        visited.add(mask)
        for flag in (start, not start):
            off = -row[0] if flag else row[-1]
            code = sum(1 << k for k in translate(row, flag, off, 0))
            if not mask & code:
                tiles.append((flag, pos+off))
                mask |= code
                break
        else:
            raise ValueError(row)
        while mask & 1:
            pos += 1
            mask >>= 1
        if mask == 0:
            return tiles


def balanced(row, w):
    answer = []
    tiles = greedy(row)
    length = len(row)*len(tiles)
    for a, shift in tiles:
        t = shift if a else shift-w
        answer.extend([(a, t), (not a, 2*length-1-w-t)])
    assert Counter(a for a, _ in answer) == {False:len(tiles), True:len(tiles)}
    full = sorted(x for a, t in answer for x in translate(row, a, t, w))
    assert full == list(range(2*length))
    return sorted(answer)


def rows_at_embedding(row, w, top):
    block = balanced(row, w)
    h = len(row)*len(block)
    return [translate(row, a, t+h*int(top ^ group), w)
            for group in (False, True) for a, t in block]


def contact_set(data):
    # Newton slopes of characters are the row averages.
    # Scale both polygons by the number of embeddings.
    m = len(data[0])
    assert all(sorted(line) == list(range(m)) for line in data)
    slopes = sorted(map(sum, zip(*data)))
    total = 0
    contacts = set()
    for k, slope in enumerate(slopes, 1):
        total += slope
        gap = total - len(data)*k*(k-1)//2
        assert gap >= 0
        if gap == 0 and k < m:
            contacts.add(k)
    assert gap == 0
    return contacts


def run_intervals():
    nrows = contacts = largest = 0
    for diameter in range(1, 46):
        for mid in [()] + list(combinations(range(1, diameter), 1)):
            row = tuple(x-13 for x in (0,)+mid+(diameter,))
            w = -5
            tiles = balanced(row, w)
            largest = max(largest, len(tiles)//2)
            nrows += 1
            if diameter > 20:
                continue
            p, q = (rows_at_embedding(row, w, i) for i in (False, True))
            x = sum(p, ())
            y = sum((a[::-1] for a in q), ())
            m = len(x)
            assert not contact_set([x, y, x])
            assert not contact_set([x, y])
            assert not contact_set([x, tuple(m-1-a for a in x)])
            # With no swap, even the middle rank is a contact.
            assert contact_set([x, x]) == set(range(1, m))
            assert m//2 in contact_set([x, sum((a[::-1] for a in p), ())])
            contacts += 1
    print("Pairs and triples of diameter at most 45, up to translation", nrows)
    print("Largest unbalanced tile count", largest)
    print("Contact tests with and without swapping", contacts)


def run_lower_bounds():
    # For any prescribed i+j=k compute the two separated Hodge
    # ordinates without appealing to monotonicity of a minimizer.
    tri = lambda i:i*(i-1)//2
    checks = 0
    for h in range(1, 101):
        for i, j in product(range(h+1), repeat=2):
            k = i+j
            a = tri(i) + h*j + tri(j) - tri(k)
            b = tri(j) + h*i + tri(i) - tri(k)
            assert a >= 0 and b >= 0
            assert (a == 0) == (i == min(k, h))
            assert (b == 0) == (i == max(0, k-h))
            assert (a+b == 0) == (k in (0, 2*h))
            checks += 1
    print("Admissible pairs of prefix counts", checks)


def run_markings():
    # Additive exponents for the cyclotomic part of the determinant.
    checks = 0
    for e, n, d, w in product(range(3, 102, 2), range(2, 12),
                               range(2, 22, 2), range(-10, 11)):
        m = 2*n*d
        b = ((m-1-w)*pow(2, -1, e)) % e
        assert (2*b+w-m+1) % e == 0
        assert (n*d*w+b*m-m*(m-1)//2) % e == 0
        checks += 1
    # Marker at one place in C2 x Cd. Its difference with one
    # rotation distinguishes every translate, even when d=2.
    tested = 0
    for d in range(2, 41, 2):
        for t in (3, 5, 7, 43):
            places = list(product(range(2), range(d)))
            rows = set()
            for x, y in places:
                vals = tuple((int((x, y)==(i, j)) -
                              int((x, (y+1)%d)==(i, j))) % t for i, j in places)
                assert sum(vals) % t == 0
                rows.add(vals)
            assert len(rows) == 2*d
            tested += 1
    assert gcd(2, 4) != 1 and not any((2*x-1)%4 == 0 for x in range(4))
    print("Half twists and determinant congruences", checks)
    print("Quadratic times cyclic marker tests", tested)
    print("Negative controls passed for missing swap and even cyclotomic order")


if __name__ == "__main__":
    run_intervals()
    run_lower_bounds()
    run_markings()
