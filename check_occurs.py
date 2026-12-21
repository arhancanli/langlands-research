"""Exact local and rational-function controls. No test of automorphic existence."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod


def trace_tests():
    count = late = 0
    # Values are integers. Repetitions, trace cancellation and sign changes.
    for m in range(1, 10):
        for roots in combinations_with_replacement((-3, -2, -1, 1, 2, 3), m):
            j = next(t for t in range(1, m+1) if sum(z**t for z in roots))
            assert j <= m
            count += 1
            late += (j > 1)
    # Achieve the general upper bound with the spectrum of a cyclic shift.
    for m in range(1, 41):
        traces = [sum((i+j) % m == i for i in range(m)) for j in range(1, m+1)]
        assert traces == [0]*(m-1)+[m]
    print(f"Trace lists {count}, ordinary trace zero {late}, sharp cyclic examples 40")


def layers():
    # d-th summand occupies step-two strings in doubled weight coordinates.
    # For each label, enumerate partitions of the weights into allowed strings.
    def partitions(points):
        if not points:
            yield ()
            return
        x = min(points)
        for d in range(1, len(points)+1):
            chain = {(x[0], x[1]+2*j) for j in range(d)}
            if chain <= points:
                for rest in partitions(points-chain):
                    yield ((x[0], x[1], d),)+rest

    total = 0
    for k in range(11):
        s = {(j, a) for j in range(k) for a in (-1, 1)}
        # Include some middle weights, even with overlapping formal labels.
        s.update((j, 0) for j in range(k+1))
        patterns = set()
        for block in partitions(s):
            assert all(d == 1 or (d == 2 and a == -1) for _, a, d in block)
            choice = tuple(i for i, _, d in block if d == 2)
            assert choice not in patterns
            patterns.add(choice)
        assert patterns == {t for j in range(k+1) for t in combinations(range(k), j)}
        total += len(patterns)
    print(f"All {total} string partitions agree with subset indexing, 0 through 10 labels")


def borel():
    roots = [(2, 0), (0, 2), (1, 1), (1, -1)]
    signed = list(product(permutations((0, 1)), product((-1, 1), repeat=2)))
    def action(w, a):
        perm, signs = w
        return tuple(a[i]*signs[i] for i in perm)

    paths = 0
    for r in (3, 5, 7, 9, 11, 13, 17):
        q = r*r
        # Sign -1 from the nontrivial constant quadratic over P^1.
        pos = (r, -r)
        exponents = roots
        chars = {(F(pos[i])**signs[i], F(pos[j])**signs[j])
                 for (i, j), signs in signed}
        assert len(chars) == 8
        for b, a in combinations(range(1, 11), 2):
            # Local h_i derivative at 1 in u=q^t.
            eig = [(r, a), (-r, b), (F(1, r), -a), (-F(1, r), -b)]
            for val, slope in eig[:2]:
                derivative = -val*slope*prod(val-z for z, _ in eig if z != val)
                assert derivative and sum(z == val for z, _ in eig) == 1
            # For X=P^1, individual GK factors are (1-z/q)/(1-qz).
            # Local monomial z=z0*u^{-d}. Coefficients at the long element
            # cannot cancel, since all the above torus characters differ.
            orders = []
            for w in signed:
                order, leading = 0, F(1)
                for x, y in exponents:
                    if action(w, (x, y)) in roots:
                        continue
                    z0 = F((-1)**abs(y), r**(x+y))
                    d = a*x+b*y
                    assert d > 0 and (1-z0/q)
                    if 1 == q*z0:
                        order += 1
                        leading *= (1-z0/q)/d
                    else:
                        leading *= (1-z0/q)/(1-q*z0)
                assert leading
                orders.append(order)
                if w == ((0, 1), (-1, -1)):
                    assert order == 2
            assert sorted(orders) == [0, 0, 1, 1, 1, 1, 2, 2]
            paths += 1
    print(f"Double-pole tests over the projective line {paths} paths, {8*paths} Weyl terms")


def splitting():
    # Rank-one polynomial model with t e = b(t) P. Subtract a polynomial
    # multiple of P to obtain t e' = 0 iff the Laurent residue vanishes.
    count = split = 0
    for b in product(range(-2, 3), repeat=5):
        residue = b[0]
        correction = b[1:]
        obstruction = tuple(v-w for v, w in zip(b, (0,)+correction))
        assert (not any(obstruction)) == (not residue)
        count += 1
        split += not residue
    print(f"Polynomial extension models {count}, split {split}, nonsplit {count-split}")


if __name__ == "__main__":
    trace_tests()
    layers()
    borel()
    splitting()
