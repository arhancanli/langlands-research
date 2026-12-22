"""Exact finite controls for the cyclic determinant and toric arguments."""

from itertools import combinations, permutations, product
from math import comb, gcd


def residues(e, generators):
    # Given a cyclic image in additive notation, movement changes
    # the ratio by 2j. Complex conjugations contribute the offsets.
    return {(s + 2*j) % e for s in generators for j in range(e)}


def check_real():
    trials = 0
    for e in range(2, 15):
        for mask in range(1 << (e-1)):
            generators = [0] + [k+1 for k in range(e-1) if mask & (1 << k)]
            if gcd(e, *generators) != 1:
                continue
            assert residues(e, generators) == set(range(e))
            trials += 1
    for e in range(2, 130):
        assert len(residues(e, [0])) == e // gcd(2, e)
        assert residues(e, [0, 1]) == set(range(e))
    # In order six, keeping only the original embedding loses three orbits.
    assert residues(6, [0]) == {0, 2, 4}
    moves = 0
    for e in range(2, 32):
        for u, v in product(range(e), repeat=2):
            done = False
            for s, j in product((0, 1), range(e)):
                x, y = (u+j) % e, (v-j) % e
                if x == (s+y) % e:
                    assert y == (x-s) % e
                    done = True
                    break
            assert done
            moves += 1
    print("PASS cyclic generator sets", trials, "fixed-pair tests", moves)
    print("PASS loss of odd classes at a single embedding in order six")


def determinant(matrix):
    if not matrix:
        return 1
    # Laplace expand on the sparsest row, with integral signs.
    row = min(range(len(matrix)), key=lambda i: sum(bool(x) for x in matrix[i]))
    value = 0
    for j, a in enumerate(matrix[row]):
        if a:
            minor = [r[:j]+r[j+1:] for i, r in enumerate(matrix) if i != row]
            value += a*(-1)**(row+j)*determinant(minor)
    return value


def check_boundary():
    ray_tests = forest_tests = 0
    for n in range(3, 12):
        for e in (2, 3, 4, 6, 8, 9, 15, 24):
            d = e*12907
            a = [*range(1, n), d//e-n*(n-1)//2]
            assert len(set(a)) == n and all(0 < 2*x < d for x in a)
            assert d // gcd(sum(a), d) == e
            for mask in range(1, (1 << n)-1):
                z = [(mask >> i) & 1 for i in range(n)]
                orders = [z[i]-z[i-1] for i in range(n)]
                power = sum(x for x, v in zip(a, orders) if v == -1)
                assert 0 < power < d
                ray_tests += 1
        # Delete any edge. The remaining cycle differences descend
        # to a unimodular coordinate system after fixing one vertex.
        edges = [[int(i == j)-int((i-1) % n == j) for j in range(1,n)]
                 for i in range(n)]
        for i in range(n):
            assert abs(determinant(edges[:i]+edges[i+1:])) == 1
            forest_tests += 1
        # A full cycle has a relation, so transversality at x=1
        # cannot be claimed by the same argument.
        assert all(sum(row[j] for row in edges) == 0 for j in range(n-1))
    print("PASS boundary ray exponents", ray_tests, "unimodular trees", forest_tests)


def check_traces():
    cases = 0
    for p in (5, 7, 11):
        for n in (3, 4):
            for powers in combinations(range(1, p-1), n):
                values = {x: 0 for x in range(1, p)}
                for ts in product(range(1, p), repeat=n):
                    x = val = 1
                    for t, b in zip(ts, powers):
                        x = (x*t) % p
                        val = val * pow(1-t, b, p) % p
                    values[x] = (values[x] + (-1)**(n-1)*val) % p
                coeffs = []
                for j in range(min(powers)+1):
                    coeff = (-1)**(n*j)
                    for b in powers:
                        coeff *= comb(b,j)
                    coeffs.append(coeff % p)
                assert coeffs[0] == 1
                for x, y in values.items():
                    assert y == sum(b*pow(x,j,p) for j,b in enumerate(coeffs)) % p
                    cases += 1
    print("PASS direct convolution versus reduced trace polynomial", cases)


def check_order():
    # For a cyclic lift the local splitting requirement concerns the
    # entire fibre. No increase in the order is allowed on any orbit.
    count = 0
    for m in range(2, 14, 2):
        for r in range(1, 6):
            for perm in permutations(range(r)):
                x = list(range(r))
                for k in range(1, m+1):
                    x = [perm[j] for j in x]
                if x != list(range(r)):
                    continue
                # Diagonal action glued to a cycle of order m.
                moves = [(i, j) for i in range(m) for j in range(r)]
                orig = moves[:]
                for k in range(1, m+1):
                    moves = [((i+1) % m, perm[j]) for i,j in moves]
                    assert (moves == orig) == (k == m)
                count += 1
    print("PASS order retained on the glued cyclic action", count)


def check_triple():
    # Additive exponent model for the character identities in (9).
    tests = 0
    for q in range(2, 34):
        for det, chi, w in product(range(q), repeat=3):
            det_c = (det + 3*chi) % q
            twist = -det-chi+w
            twist_c = -det_c+chi+w
            assert (chi+twist_c-twist) % q == 0
            assert (det+3*twist-(3*w-det-det_c)) % q == 0
            twist_gamma = -(-det+3*w)+chi+w
            assert (twist_gamma+twist+w) % q == 0
            tests += 1
    signed = (-1, 0, 1)
    def commutes_with_negation(order):
        return all(order[1-i] == -order[1+i] for i in signed)
    rotations = [a for a in permutations(signed) if commutes_with_negation(a)]
    assert rotations == [signed, signed[::-1]]
    print("PASS centering in cyclic character groups", tests, "ternary row actions", len(rotations))


if __name__ == "__main__":
    check_real()
    check_boundary()
    check_traces()
    check_order()
    check_triple()
