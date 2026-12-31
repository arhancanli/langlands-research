"""Independent finite checks for the allocation and specialization arguments."""
from fractions import Fraction
from itertools import combinations, product
from math import prod


def sums(data):
    total = 0
    out = [total]
    for step in data:
        total += step
        out.append(total)
    return out


def least(heights, d):
    n = len(heights[0]) - 1
    return min(heights[0][i] + heights[1][d - i]
               for i in range(max(0, d - n), min(n, d) + 1))


def example(n, signs, t, draws, means):
    """The two twists are allowed to have unequal slope lists in this test."""
    heights = []
    slopes = []
    m = len(signs)
    for j in (0, 1):
        block = [sorted(draws(i, j, k) + (1 - 2*j) * t * s
                        for k in range(n)) for i, s in enumerate(signs)]
        heights.append(block)
        ave = [Fraction(sum(r[k] for r in block), m) for k in range(n)]
        # Replacing consecutive entries of a sorted list by their mean
        # increases all its partial sums and preserves the full sum.
        for start, stop in means[j]:
            mean = sum(ave[start:stop]) / (stop - start)
            ave[start:stop] = [mean] * (stop - start)
        assert ave == sorted(ave)
        slopes.append(ave)
    joint = [sums(sorted(x + y)) for x, y in zip(*heights)]
    H = [Fraction(sum(vals), m) for vals in zip(*joint)]
    N = sums(sorted(slopes[0] + slopes[1]))
    block_sum = [sums(s) for s in slopes]
    assert all(least(block_sum, d) == N[d] for d in range(2*n + 1))
    assert H[0] == N[0] and H[-1] == N[-1]
    return [d for d in range(1, 2*n) if H[d] >= N[d]]


def allocations():
    cases = 0
    ranks = 0
    for n in range(1, 13):
        for m in range(2, 7):
            for signs in product((-1, 1), repeat=m):
                if min(signs) == max(signs):
                    continue
                for k in (0, 1, 2):
                    def jumps(i, j, u):
                        return ((i + 2*j + k) % 5 - 2) * (n+1) + u*(u+k+1)
                    choices = ((), ((0, n),), ((0, (n+1)//2),))
                    bad = example(n, signs, 3*(n+2)**2, jumps,
                                  (choices[k], choices[(2*k) % 3]))
                    assert not bad, (n, signs, k, bad)
                    cases += 1
                    ranks += 2*n - 1
        # With the same order at every label the middle rank can be a contact.
        assert n in example(n, [1, 1], 10*n, lambda i, j, u: u, ((), ()))
        # A translation that is too small need not remove all contacts.
        if n > 1:
            assert 2 in example(n, [1, -1], 1, lambda i, j, u: 4*u, ((), ()))
    print("Opposite orders:", cases, "merges,", ranks, "interior ranks")
    print("Same order and insufficient separation negative controls passed")


def generic(values, cyclo, size):
    return all((x - y - cyclo) % size != 0
               for i, x in enumerate(values)
               for j, y in enumerate(values) if i != j)


def rotations():
    # In additive exponents the old roots occupy the subgroup of order m
    # and the independent rotation occupies the subgroup of prime order b.
    tested = 0
    old_one = 0
    for m in range(2, 10):
        b = 11
        for n in range(2, min(m, 4) + 1):
            for vals in combinations(range(m), n):
                for c in range(m):
                    if not generic(vals, c, m):
                        continue
                    if c == 0:
                        assert not generic(vals + vals, c, m)
                        old_one += 1
                    for k in range(1, b):
                        ys = [b*x + s*m*k for x in vals for s in (-1, 1)]
                        assert generic(ys, b*c, m*b)
                        tested += 1
    assert not generic([1, 3, 6, 1, 3, 6], 0, 7)
    assert old_one > 0
    print("Genericity after independent rotations:", tested, "tests")
    print("Old inputs failing with a trivial extra factor:", old_one)


def cycles():
    tests = 0
    differing = 0
    for e, f, g, h in product(range(1, 8), repeat=4):
        for sign in (-1, 1):
            a, b, c = sign*f*h, sign*e*h, sign*e*g
            assert a*e == b*f and b*g == c*h
            assert a != 0 and b != 0 and c != 0
            tests += 1
            differing += int(b*g != b*f)
    assert differing > 0
    # Two horizontal branches with opposite signs can cancel.
    assert sum(t*w for t, w in zip((3, -2), (2, 3))) == 0
    # Vertical torsion at a single degree contributes one length on
    # each side of the degree shift, independently of nilpotence order.
    for module_size, exponent in product(range(1, 10), repeat=2):
        rank = max(0, module_size - exponent)
        ker = module_size - rank
        coker = min(module_size, exponent)
        assert ker == coker
    print("Two specializations:", tests, "tests,", differing, "unequal lengths")
    print("Horizontal cancellation and vertical torsion controls passed")


def scaling():
    tests = 0
    for n in range(2, 40):
        for j in range(1, n + 1):
            assert j*(n-j) - j*(n-1) == -j*(j-1)
            lam = [2*i - n for i in range(n)]
            h = [i + w for i, w in enumerate(lam)]
            assert sum(h[:j]) - sum(lam[:j]) == j*(j-1)//2
            assert prod(2**k for k in range(j)) == 2**(j*(j-1)//2)
            tests += 1
    print("Spherical normalization exponents:", tests, "tests")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization")
    allocations()
    rotations()
    cycles()
    scaling()
