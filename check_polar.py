"""Small exact checks and failure cases for the all-prime irreducibility argument."""
from fractions import Fraction
from itertools import product
from math import factorial, prod


def rank(rows, p=None):
    a = [[x % p if p else Fraction(x) for x in row] for row in rows]
    r = 0
    for c in range(len(a[0])):
        k = next((i for i in range(r, len(a)) if a[i][c]), None)
        if k is None:
            continue
        a[r], a[k] = a[k], a[r]
        z = pow(a[r][c], -1, p) if p else 1 / a[r][c]
        a[r] = [(x * z) % p if p else x * z for x in a[r]]
        for j, row in enumerate(a):
            if r != j and row[c]:
                new = [x - row[c] * y for x, y in zip(row, a[r])]
                a[j] = [x % p for x in new] if p else new
        r += 1
    return r


def mul(x, y, p=None):
    a, b, c, d = x
    u, v, w, z = y
    ans = (a*u + b*w, a*v + b*z, c*u + d*w, c*v + d*z)
    return tuple(t % p for t in ans) if p else ans


def inverse_sl(x, p):
    a, b, c, d = x
    assert (a*d - b*c) % p == 1
    return d, -b % p, -c % p, a


def conjugate(x, y, p):
    return mul(mul(x, y, p), inverse_sl(x, p), p)


def commute(group, p=None):
    """Dimension of the simultaneous linear commutant, valid after base change."""
    basis = [tuple(int(i == j) for j in range(4)) for i in range(4)]
    equations = []
    for g in group:
        cols = [[u-v for u, v in zip(mul(x, g), mul(g, x))] for x in basis]
        equations.extend(zip(*cols))
    return 4 - rank(equations, p)


def traces():
    # A weight separation model over norm 4. The row at m = 0 is unavailable.
    z = (1, -1, 2, -2, 4, -4)
    rows = [[x**m for x in z] for m in range(1, 7)]
    assert rank(rows) == 6 and rank(rows[:-1]) == 5
    # A zero root would be invisible, as would weight mixing with a shared root.
    assert rank([[x**m for x in z+(0,)] for m in range(1, 8)]) == 6
    assert rank([[1**m, 1**m] for m in range(1, 8)]) == 1
    print("PASS positive power sums recover six distinct nonzero roots' coefficients")
    print("PASS zero and coincident roots give the predicted losses of rank")


def dihedral():
    I = (1, 0, 0, 1)
    R, S = (0, -1, 1, 0), (1, 0, 0, -1)
    rotations = {I, R, mul(R, R), mul(mul(R, R), R)}
    group = rotations | {mul(S, g) for g in rotations}
    assert len(group) == 8 and all(mul(a, b) in group for a in group for b in group)
    for subgroup, dim in [(group, 1), (rotations, 2), ({I, mul(R, R)}, 4)]:
        assert commute(subgroup) == dim
        for a in range(1, 6):
            values = [g[0]+g[3] for g in subgroup]
            # Three copies of the square, twisted by determinant.
            scaled = [3*(g[0]*g[3]-g[1]*g[2])*(g[0]+g[3])**2 for g in subgroup]
            total = sum(abs(t)**a for t in scaled)
            assert total == 3**a * sum(t**(2*a) for t in values)
            if a == 1:
                assert total == 3*dim*len(subgroup)
    assert commute(group, 5) == 1 and commute(rotations, 5) == 2
    assert all(mul(g, R) == tuple((g[0]*g[3]-g[1]*g[2])*x for x in mul(R, g))
               for g in group)
    print("PASS dihedral commutants 1, 2, 4 and tensor moments through exponent five")
    print("PASS a quadratic self-twist witnesses the loss on restriction")


def solvable():
    # The quaternion subgroup of SL(2,3) forces the nonscalar derived-term case.
    p = 3
    I, r, s = (1, 0, 0, 1), (0, 1, 2, 0), (1, 1, 1, 2)
    group = {g for g in product(range(p), repeat=4) if (g[0]*g[3]-g[1]*g[2]) % p == 1}
    Z = {I, mul(r, r, p)}
    Q = {mul(a, z, p) for a in (I, r, s, mul(r, s, p)) for z in Z}
    assert len(group) == 24 and len(Z) == 2 and len(Q) == 8
    assert all(conjugate(g, x, p) in Q for x in Q for g in group)
    assert all(mul(conjugate(a, b, p), inverse_sl(b, p), p) in Z for a in Q for b in Q)
    assert all(mul(conjugate(a, b, p), inverse_sl(b, p), p) in Q for a in group for b in group)
    assert commute(group, p) == commute(Q, p) == 1
    orbit = {conjugate(g, r, p) for g in group}
    stabilizer = {g for g in group if conjugate(g, r, p) == r}
    assert len(orbit) == 6 <= factorial(2)**3
    assert len(stabilizer) == 4 and commute(stabilizer, p) == 2
    assert rank([I, r, s, mul(r, s, p)], p) == 4
    print("PASS solvable group of order 24, four scalar classes and orbit size six")


def boundary():
    p = 5
    upper = {(a, b, 0, d) for a, b, d in product(range(p), repeat=3) if a*d % p}
    assert commute(upper, p) == 1
    assert all(g[2] == 0 for g in upper)
    assert not any(all((g[0]*t + g[1] - t*g[3]) % p == 0 for g in upper) for t in range(p))
    # The translation by one even rules out a complementary line after extension.
    assert (1, 1, 0, 1) in upper
    # A bounded-index subgroup of a torus can lose equations at the cutoff.
    units = range(1, 13)
    squares = {x*x % 13 for x in units}
    assert len(squares) == 6
    representatives = (1, 2)
    assert rank([[x**i for i in range(6)] for x in squares], 13) == 6
    assert all((x**6-1) % 13 == 0 for x in squares)
    assert any((x**6-1) % 13 != 0 for x in units)
    assert all(prod((x*pow(t, -1, 13))**6-1 for t in representatives) % 13 == 0
               for x in units)
    print("PASS reducible upper triangular example with scalar commutant")
    print("PASS index two multiplies the test degree from six to twelve")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimization to retain assertions")
    traces()
    dihedral()
    solvable()
    boundary()
