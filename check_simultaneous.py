"""Exact finite controls for simultaneous specialization.

These calculations check the algebra of the examples only. They do not
establish the geometric comparison, global existence or local compatibility.
"""

from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb, gcd


def check(ok, details):
    if not ok:
        raise ArithmeticError(details)


def delayed_detection():
    # h = diag(1,...,n+1), f = (1,...,1).  The observing row is a
    # finite-difference functional. The observed powers can begin with
    # arbitrarily long strings of zeros even for positive, invertible h.
    cases = 0
    for n in range(1, 29):
        weights = [(-1)**(n-i)*comb(n, i) for i in range(n+1)]
        vals = [sum(w*(i+1)**j for i, w in enumerate(weights))
                for j in range(3*n+5)]
        check(not any(vals[:n]) and all(x > 0 for x in vals[n:]), n)
        poly = [1]
        for root in range(1, n+2):
            poly = [a-root*b for a, b in zip([0]+poly, poly+[0])]
        for j in range(len(vals)-n-1):
            check(sum(a*b for a, b in zip(poly, vals[j:])) == 0, (n, j))
            cases += 1

    # A singular h allows a nonzero first coordinate at index 0 alone.
    # With h = diag(-2,2) even infinitely many late zeros may occur.
    # A nonnormal h can kill the whole tail with h f still visible.
    singular = [0**j for j in range(9)]
    alternating = [2**j-(-2)**j for j in range(24)]
    check(singular[0] and not any(singular[1:]), "zeroth")
    check(all(bool(t) == bool(j % 2) for j, t in enumerate(alternating)), "gaps")
    x, y = 0, 1
    nilpotent = []
    for _ in range(7):
        nilpotent.append(x)
        x, y = y, 0
    check(nilpotent[1] and not any(nilpotent[2:]), "adjoint hypothesis")
    print("Moment recurrences checked", cases, "longest initial gap", 28)
    print("First-index, self-adjointness and eventual-detection controls passed")


def denominator():
    # A module k[t]/t^n plus a free summand. Localization kills exactly
    # the torsion summand. The order needed for a particular class varies.
    cases = 0
    for n in range(1, 19):
        for i in range(n):
            for j in range(n):
                # t^i and t^j occupy two independent torsion summands.
                # Shift in k[t]/t^n is truncated binary left shift.
                mask = (1 << n)-1
                a, b = 1 << i, 1 << j
                stop = n-min(i, j)
                for p in range(n+3):
                    vanished = not ((a << p | b << p) & mask)
                    check(vanished == (p >= stop), (n, i, j, p))
                    check((1 << p) != 0, "free summand")
                    cases += 1
    print("Torsion and free shift controls", cases)


def joint_corner():
    # D is the algebra of upper triangular 2x2 matrices over F_3, acting
    # on column vectors. B acts on a multiplicity space as a central
    # Jordan block of size two at 0 and a scalar at 1. In the joint
    # quotient at 0, retain the second diagonal character of D. This is
    # a subquotient, but there is no simultaneous eigenvector for it.
    matrices = list(product(range(3), repeat=3))
    zero = (0,)*6

    def d(m, x):
        a, b, c = m
        return tuple(t for r, s in zip(x[::2], x[1::2])
                     for t in ((a*r+b*s) % 3, c*s % 3))

    def central(x):
        return x[2:4]+(0, 0)+x[4:6]

    def sub(x, y):
        return tuple((a-b) % 3 for a, b in zip(x, y))

    def scalar(c, x):
        return tuple(c*a % 3 for a in x)

    counts = Counter()
    for x in product(range(3), repeat=6):
        for m in matrices:
            check(d(m, central(x)) == central(d(m, x)), "commutation")
        if x == zero:
            continue
        witness = all(d(m, x) != zero or m[-1] == 0 for m in matrices)
        if witness:
            counts["witness"] += 1
        for r in range(3):
            image = sub(central(x), scalar(r, x))
            if image != zero:
                continue
            if witness:
                counts["joint", r] += 1
            if all(d(m, x) == scalar(m[-1], x) for m in matrices):
                counts["eigen"] += 1
        # J is cut out by b=0. Its image ideal in the action kills the
        # quotient by the range of b, but is nonzero on the original.
        check(central(x)[2:4] == (0, 0), "quotient")
    check(counts["joint", 0] == counts["joint", 1] == 6, counts)
    check(counts["joint", 2] == counts["eigen"] == 0, counts)
    check(central((0, 0, 1, 0, 0, 0)) != zero, "non-reduced source")
    print("Triangular Hecke model", counts["witness"], "cyclic witnesses,",
          counts["joint", 0], "at central value zero, no joint eigenvector")


def rank_over_q(rows):
    """Fraction-free elimination with content reduction."""
    pivots = {}
    for row in rows:
        while any(row):
            i = next(i for i, x in enumerate(row) if x)
            if i not in pivots:
                pivots[i] = row
                break
            v = pivots[i]
            row = [a*v[i]-b*row[i] for a, b in zip(row, v)]
            g = gcd(*row)
            if g > 1:
                row = [x//g for x in row]
    return len(pivots)


def diagonal_rank(b, c, power, diagonal):
    # Each column of (J_b tensor 1 + 1 tensor J_c)^power lies in
    # one homogeneous degree. Find ranks of those matrices individually.
    total = 0
    for degree in range(b+c-1):
        source = [i for i in range(b) if 0 <= degree-i < c]
        target = [i for i in range(b) if 0 <= degree-power-i < c]
        rows = [[comb(power, i-j)
                 if 0 <= i-j <= power and (diagonal or i-j == power)
                 else 0 for i in source] for j in target]
        total += rank_over_q(rows)
    return total


def ranks():
    cases = wrong = 0
    for b, c in product(range(1, 12), repeat=2):
        sizes = range(b+c-1, abs(b-c), -2)
        check(sum(sizes) == b*c, (b, c))
        for s in range(b+c+1):
            diagonal = diagonal_rank(b, c, s, True)
            original = diagonal_rank(b, c, s, False)
            check(diagonal == sum(max(0, u-s) for u in sizes), (b, c, s))
            check(original == c*max(0, b-s) <= diagonal, (b, c, s, original))
            wrong += original != diagonal
            cases += 1
    check(diagonal_rank(2, 3, 2, True) == 2 and diagonal_rank(2, 3, 2, False) == 0,
          "paper example")
    print("Weil-Deligne and diagonal power ranks", cases, "pairs,",
          wrong, "disagreements if the Arthur term is dropped")


def recover_blocks():
    # Encode 3 distinct pure irreducibles sharing the same real weight.
    types = list(product(range(3), range(1, 7)))
    cases = 0
    for length in range(1, 5):
        for blocks in combinations_with_replacement(types, length):
            profile = Counter((i, j) for i, b in blocks
                              for j in range(1-b, b, 2))
            found = Counter({(i, b): profile[i, b-1]-profile[i, b+1] for i, b in types})
            check(all(v >= 0 for v in found.values()) and +found == Counter(blocks),
                  (blocks, found))
            cases += 1
    print("Recovered complete shifted block lists", cases)


if __name__ == "__main__":
    delayed_detection()
    denominator()
    joint_corner()
    ranks()
    recover_blocks()
