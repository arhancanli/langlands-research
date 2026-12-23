"""Exact finite controls for A mixed moment in rank six.

These tests have no automorphic input. The interval tests construct actual
disjoint unions or exhaust the possible two-sided coverings of a prefix.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def first_conflict(a, b, limit):
    # Independent mask comparison. Prefix bits record positions already used,
    # even for copies which extend far outside the prefix.
    rect = sum(1 << i for i in (0, a, b, a+b))
    states = {(rect, 15)}
    for i in range(1, limit + 1):
        new = set()
        x, y = rect << i, 15 << i
        for left, right in states:
            for l in (left, left | x) if not left & x else (left,):
                for r in (right, right | y) if not right & y else (right,):
                    if not ((l ^ r) & (1 << i)):
                        new.add((l, r))
        states = new
        if not new:
            return i
    return None


def shifts(a, b):
    if b == 2*a:
        return list(range(a))
    if a in (1, 2) and b >= 4:
        return [0, 3-a]
    if a == 3 and b >= 12:
        return [0, 1, 2, 6, 7, 8]
    if a >= 4 and b >= a+4:
        return [0, 1, 2, 3]
    return []


def rectangle_checks():
    table = {(1, 3): 3, (2, 3): 3, (3, 4): 4, (3, 5): 5, (3, 7): 9,
             (3, 8): 9, (3, 9): 9, (3, 10): 10, (3, 11): 39}
    for (a, b), end in table.items():
        # An overlap in the future can be rejected as soon as both of
        # its copies have been placed, possibly before the stated end.
        assert first_conflict(a, b, end) is not None
    yes = no = 0
    for a, b in combinations(range(1, 121), 2):
        starts = shifts(a, b)
        if starts:
            occupied = sorted(t+r for t in starts for r in (0, a, b, a+b))
            assert len(set(occupied)) == 4*len(starts)
            for i in range(0, len(occupied), 4):
                assert occupied[i+3] - occupied[i] == 3
            yes += 1
        else:
            if (a, b) not in table:
                assert a >= 4 and b-a <= 3
                assert first_conflict(a, b, 3) is not None
            no += 1
    print("Rectangles through step 120,", yes, "constructions and", no, "obstructions")
    for b in range(4, 10005):
        s = (0, 1, 2, b, b+1, b+2)
        pairs = [(i, j) for i, j in combinations(s, 2) if i+j == b+2]
        assert len(pairs) == 3
        steps = []
        for pair in pairs:
            i, j, k, l = (x for x in s if x not in pair)
            assert i+l == j+k
            steps.append((j-i, k-i))
        assert steps == [(1, b-1), (2, b), (1, b+1)]
        assert all(shifts(a, c) for a, c in steps) == (b >= 5)
    print("Real six-jump lists, 10000 passing examples and the B=4 boundary")


def random_variable_checks():
    n = 0
    for p in range(1, 7):
        for degrees in combinations(range(2, 9), p):
            probs = tuple(F(1, d) for d in degrees)
            s = sum(probs)
            moments = [0]*5
            for bits in product((0, 1), repeat=p):
                m = prod(x if b else 1-x for x, b in zip(probs, bits))
                z = sum(bits)-s
                for j in range(5):
                    moments[j] += m*z**j
            assert moments[0] == 1 and moments[1] == 0
            assert moments[2] == sum(x*(1-x) for x in probs)
            assert moments[4] <= s+3*s*s
            n += 1
    # Pairwise independence alone does not imply the fourth-moment bound.
    # All nonzero linear forms on a uniformly distributed binary vector.
    m = 7
    size = (1 << m) - 1
    z = [sum(bin(v & x).count("1") % 2 for v in range(1, size+1))
         - F(size, 2) for x in range(size+1)]
    s = F(size, 2)
    assert sum(z) == 0 and sum(x*x for x in z) == F(size*(size+1), 4)
    assert sum(x**4 for x in z)/(size+1) > s+3*s*s
    print("Independent field-test models,", n, "exact fourth moments and a pairwise-only counterexample")


def column(parts, j):
    # Sparse nilpotents with arbitrary Jordan lengths.
    stop = 0
    for width in parts:
        stop += width
        if j < stop:
            return [] if j == stop - width else [j-1]
    raise AssertionError


def tensor_action(lists, basis):
    out = defaultdict(int)
    for v, value in basis.items():
        for k, parts in enumerate(lists):
            for j in column(parts, v[k]):
                out[v[:k]+(j,)+v[k+1:]] += value
    return dict(out)


def compare(left, right, swap):
    count = 0
    for v in product(*(range(sum(parts)) for parts in left)):
        x = {v: 1}
        y = {swap(v): 1}
        while x:
            x = tensor_action(left, x)
            y = tensor_action(right, y)
            assert y == {swap(i): k for i, k in x.items()}
            count += 1
    return count


def flip_checks():
    total = 0
    for m in (6, 8, 10, 14):
        r1, d1 = (m-2, 2), (3, 1, m-4)
        r2, d2 = (4, 3, 1), (2, 6)
        total += compare((d1, r1, d2), (r1, d1, d2), lambda v: (v[1], v[0], v[2]))
        total += compare((d2, d1, r2), (r2, d1, d2), lambda v: (v[2], v[1], v[0]))
    print("Tensor permutations,", total, "basis and power comparisons including unequal ranks")


def degree_checks():
    count = 0
    for size in range(2, 101):
        for residue_degree in range(1, size+1):
            if size % residue_degree:
                continue
            for k in range(1, 101):
                weight = sum(residue_degree for _ in range(size//residue_degree) if k % residue_degree == 0)
                assert weight == size*(k % residue_degree == 0)
                count += 1
    print("Unramified residue degrees,", count, "log-weight comparisons")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require assertions")
    rectangle_checks()
    random_variable_checks()
    flip_checks()
    degree_checks()
