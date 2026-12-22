"""Finite controls for determinant transport and binary induction. Python 3.9+."""

from itertools import combinations, product, combinations_with_replacement
from math import gcd


def shapes(n, floor=1):
    if not n:
        yield ()
    for d in range(floor, n+1):
        for rest in shapes(n-d, d):
            yield (d, *rest)


def masks(n):
    for j in range(n+1):
        for entries in combinations(range(n), j):
            yield sum(1 << i for i in entries)


def partition_tests():
    total = pair_count = 0
    for size in range(1, 11):
        for dims in shapes(size):
            parts, offset = [], 0
            for d in dims:
                parts.append(tuple(range(offset, offset+d)))
                offset += d
            # Evaluate a formal sum on diag(t,t^{-1}) in each block,
            # using the final entry against each of the other entries.
            def derived(coeff):
                return tuple(coeff[i] - coeff[block[-1]] for block in parts for i in block[:-1])

            zeros = []
            for mask in masks(size):
                coeff = [(mask >> i) & 1 for i in range(size)]
                vanishes = not any(derived(coeff))
                full = all(len({coeff[i] for i in block}) == 1 for block in parts)
                assert vanishes == full
                if vanishes and mask:
                    zeros.append(mask)
                total += 1
            atoms = {x for x in zeros if not any(x != y and x & y == y for y in zeros)}
            assert atoms == {sum(1 << i for i in block) for block in parts}
            for left, right in combinations(parts, 2):
                for (a, aa), (b, bb) in product(*[combinations_with_replacement(B, 2)
                                                   for B in (left, right)]):
                    coeff = [0] * size
                    for k in (a, aa):
                        coeff[k] += 1
                    for k in (b, bb):
                        coeff[k] -= 1
                    eq = not any(derived(coeff))
                    assert eq == ({a, aa} == set(left) and {b, bb} == set(right))
                    if eq:
                        assert max(len(left), len(right)) <= 2
                        assert sum(coeff[k] for k in left) == 2
                        assert sum(coeff[k] for k in right) == -2
                    pair_count += 1
    print("PASS subset and minimal-block tests", total)
    print("PASS cross-block pair comparisons", pair_count)
    # The deliberately equal determinants in two binary blocks leave
    # a genuine pair-sum equality. Distinguishing the tags is essential.
    assert 8 + (-8) == 3 + (-3)
    assert 8 + (-8) == 2 * 0
    # A lone size-three test cannot distinguish a true three-block
    # from a line plus a two-block with the same total determinant.
    weights = [2, 4, -1, 11, 17, -23]
    assert sum(weights[:3]) == sum(weights[3:])
    assert weights[0] + weights[1] != sum(weights[1:3])
    print("PASS short-block and merged-subset negative controls")


def characters():
    tests = 0
    for p in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        order = p*p-1
        for n in range(3, 26, 2):
            if gcd(p+1, n) != 1:
                continue
            u = pow(n, -1, p+1)
            v = (1-u*n)//(p+1)
            k = n*(n-1)//2
            for w in range(-6, 7):
                for z in range(p+1):
                    c = p+1
                    d = (w*n + z*(p-1)) % order
                    assert (d*(p+1) - c*w*n) % order == 0
                    x = (c*k-d) % order
                    y = c*(n-1-w) % order
                    beta = (u*x+v*y) % order
                    assert (beta*n-x) % order == (beta*(p+1)-y) % order == 0
                    tests += 1
    # The norm constraint alone need not suffice if gcd(n,p+1)>1.
    p, n, x, y = 5, 3, 4, 0
    assert (x*(p+1)-y*n) % 24 == 0
    assert all((b*n-x) % 24 or (b*(p+1)-y) % 24 for b in range(24))
    print("PASS simultaneous determinant and multiplier equations", tests)


def intervals():
    total = 0
    for e in range(1, 121):
        for d in range(1, e+1):
            if e % d:
                continue
            for a, w in ((-97, -14), (0, 0), (41, 21)):
                m = 4*e
                shifts = [2*d*j + b-a for j in range(e//d) for b in range(d)]
                paired = [m-1-w-s for s in shifts]
                lower = [h+s for h in (a, a+d) for s in shifts]
                upper = [w-h+s for h in (a, a+d) for s in paired]
                assert sorted(lower) == list(range(2*e))
                assert sorted(lower + upper) == list(range(m))
                total += 1
    print("PASS binary labels including both reflected halves", total)
    for labels, plane_sum, expected in [((0,1,2,6,10), 3, True),
                                        ((0,1,2,4,7), 3, True),
                                        ((0,1,2,4,6), 3, False),
                                        ((0,1,3,4,8), 4, False)]:
        choices = [sorted(set(labels)-set(pair)) for pair in combinations(labels, 2)
                   if sum(pair) == plane_sum]
        assert choices and all(min(b-a,c-b) >= 3 for a,b,c in choices) == expected
    print("PASS constrained triples with positive and negative examples")


if __name__ == "__main__":
    partition_tests()
    characters()
    intervals()
