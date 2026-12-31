"""Exact finite controls for the companion descent paper. Python standard library only."""

from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb


def descent_s4():
    """N is the four group of double transpositions, with quotient S3."""
    # Columns are identity, transposition, double transposition, 3-cycle, 4-cycle.
    table = ((1, 1, 1, 1, 1), (1, -1, 1, 1, -1),
             (2, 0, 2, -1, 0), (3, 1, -1, 0, -1), (3, -1, -1, 0, 1))
    sizes = (1, 6, 3, 8, 6)
    for x, y in product(table, repeat=2):
        assert sum(s * a * b for s, a, b in zip(sizes, x, y)) == 24 * (x == y)
    # Brauer identity 1 = Ind_C2(1) - Ind_C3(omega) in S3.
    assert tuple(x - y for x, y in zip((3, 1, 0), (2, 0, -1))) == (1, 1, 1)
    d8_types = (0, 4, 2, 4, 1, 2, 1, 2)  # r^j, then r^j s with s a transposition
    d8 = [tuple(e ** j * f ** b for b in range(2) for j in range(4))
          for e, f in product((-1, 1), repeat=2)]
    d8.append((2, 0, -2, 0, 0, 0, 0, 0))
    for x, y in product(d8, repeat=2):
        assert sum(a * b for a, b in zip(x, y)) == 8 * (x == y)
    examined = top = good = negative = permuted = 0
    for c in product(range(-2, 3), repeat=5):
        examined += 1
        vals = tuple(sum(a * b for a, b in zip(c, col)) for col in zip(*table))
        n, _, dbl, tri, _ = vals
        assert (n + 3 * dbl) % 4 == (n - dbl) % 4 == 0
        fixed, moving = (n + 3 * dbl) // 4, (n - dbl) // 4
        if fixed not in (0, 1) or moving not in (0, 1):
            continue
        top += 1
        # A4 characters 1, omega, omega^2, standard restriction. The two
        # inverse classes of 3-cycles have the same input value tri.
        a4_nums = [n + 3 * dbl + 8 * tri, n + 3 * dbl - 4 * tri,
                   n + 3 * dbl - 4 * tri, 3 * n - 3 * dbl]
        d8_nums = [sum(vals[t] * u for t, u in zip(d8_types, row)) for row in d8]
        assert all(a % 12 == 0 for a in a4_nums) and all(a % 8 == 0 for a in d8_nums)
        honest = min(a4_nums + d8_nums) >= 0
        assert honest == (min(c) >= 0)
        if not honest:
            negative += 1
            continue
        good += 1
        permuted += moving
        # Pair the permutation character on the projectors against
        # the two inducing characters, including the negative term.
        fp = (fixed + 3 * moving, fixed + moving, fixed)
        c2 = (fp[0] + fp[1]) // 2
        c3 = (fp[0] - fp[2]) // 3
        assert c2 - c3 == fixed + moving == sum(a * a for a in c)
        assert all(a in (0, 1) for a in c)
        assert c[0] + c[1] == fixed and c[3] + c[4] == moving and c[2] == 0
    assert permuted > 0 and negative > 0 and good == 9 and top == negative + good
    print(f"S4 descent: {examined} signed sums, {top} multiplicity-free restrictions, "
          f"{negative} rejected, {good} honest, {permuted} with a three-element orbit")


def repeated_type():
    group = tuple(product(range(2), repeat=2))
    def virtual(g):
        return sum((-1 if h == (0, 0) else 1) * (-1) ** sum(a*b for a, b in zip(g, h))
                   for h in group)
    assert virtual((0, 0)) == 2 and sum(map(virtual, group)) == -4
    assert all(virtual(g) == -2 for g in group if g != (0, 0))
    print("Repeated-type control: nonnegative on every cyclic restriction, trivial multiplicity -1")


def segments(width=5, size=5):
    intervals = tuple((a, b) for a in range(width) for b in range(a, width))
    def linked(u, v):
        a, b = u
        c, d = v
        return a < c <= b+1 and b < d
    registered = {}
    tested = unlinked = defective = 0
    for n in range(size+1):
        for family in combinations_with_replacement(intervals, n):
            tested += 1
            bad = any(linked(u, v) for u in family for v in family)
            rank = {(a, b): sum(l <= a <= b <= r for l, r in family) for a, b in intervals}
            counts = tuple(rank[x, x] for x in range(width))
            recovered = Counter()
            defect = False
            for a, b in intervals:
                value = rank[a, b]
                lower = min(counts[a:b+1])
                assert value <= lower
                defect |= value < lower
                mult = (value - rank.get((a-1, b), 0) - rank.get((a, b+1), 0)
                        + rank.get((a-1, b+1), 0))
                assert mult >= 0
                if mult:
                    recovered[a, b] = mult
            assert recovered == Counter(family)
            assert bad == defect
            if bad:
                defective += 1
            else:
                unlinked += 1
                assert counts not in registered
                registered[counts] = family
    assert tested == comb(len(intervals) + size, size) == unlinked + defective
    print(f"Segments: {tested} multisets, {unlinked} unique unlinked supports, "
          f"{defective} linked with a strict rank loss")


def twists():
    # Pair a one-dimensional Hom space with each irreducible of S3 and
    # compare with signed induction from C2/C3. Test the zero space too.
    irreps = ((1, 1, 1), (1, -1, 1), (2, 0, -1))
    cases = 0
    for line in ((0, 0, 0), *irreps[:2]):
        for w in irreps:
            x = tuple(u*v for u, v in zip(line, w))
            inv = (x[0] + 3*x[1] + 2*x[2]) // 6
            assert inv == (w == line)
            # Induced trivial minus induced nontrivial, tested on the product.
            assert inv == (x[0] + x[1]) // 2 - (x[0] - x[2]) // 3
            cases += 1
    assert cases == 9
    print(f"Twisted poles: {cases} exact pairings including the two-dimensional twist")


def determinant():
    count = 0
    for n in range(2, 79):
        for k in range(1, 9):
            modulus = 200*n + 2*k + 101
            assert modulus % 2 and modulus > 100*n + 100
            before = -n + n*(modulus-1)//2 - n*(n-1)//2
            sym = n*(n-1)//2
            assert before - sym == n*((modulus-1)//2 - n)
            count += 1
    print(f"Split switching prime: {count} determinant exponent identities")


if __name__ == "__main__":
    descent_s4()
    repeated_type()
    segments()
    twists()
    determinant()
