"""Exact controls for the rank-six comparison. Python 3.9 or later."""

from collections import Counter, deque
from itertools import combinations, permutations, product
from math import prod
import sys

if not __debug__:
    sys.exit("Use Python without -O so all assertions run.")

# Z[X_1^{+/-1},...,X_8^{+/-1}]. A term records a root, and its
# coefficient records its signed multiplicity, including collisions.
ID = (0,) * 8


class ListRing(dict):
    def __init__(self, items=()):
        super().__init__((k, v) for k, v in dict(items).items() if v)

    def __add__(self, other):
        out = Counter(self)
        out.update(other)
        return ListRing(out)

    def __neg__(self):
        return ListRing({m: -c for m, c in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        result = Counter()
        for a, x in self.items():
            for b, y in other.items():
                result[tuple(i + j for i, j in zip(a, b))] += x * y
        return ListRing(result)

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        return prod([self] * n, start=one)

    def dual(self):
        return ListRing({tuple(-i for i in k): c for k, c in self.items()})

    def __truediv__(self, other):
        assert list(other.values()) == [1]
        return self * other.dual()


one = ListRing({ID: 1})
zero = ListRing()
p, q, r, s, t, w, x, y = [ListRing({tuple(int(i == j) for i in range(8)): 1})
                           for j in range(8)]
roots = [p, q, r, s, t, w]


def wedge(L, k):
    # Enumerate subsets of actual positions before collecting duplicates.
    assert all(c > 0 for c in L.values())
    positions = [ListRing({a: 1}) for a, c in L.items() for _ in range(c)]
    return sum((prod(I, start=one) for I in combinations(positions, k)), zero)


def end(L):
    return L * L.dual()


def check_pair():
    A, B = p + q, r + s + t + w
    a, b = wedge(A, 2), wedge(B, 4)
    R, Y = A + B, A + x*B
    D = wedge(Y, 2)/a - x*wedge(R, 2)/a
    E = (x**2*b*wedge(Y.dual(), 2) - x*b*wedge(R.dual(), 2))/a
    assert D+x*E == (one-x)*(one-x**2*b/a**2)
    assert D+E != D+x*E  # deleting the final scalar changes the identity
    assert wedge(B.dual(), 2) == wedge(B, 2)/b
    print("PASS two plus four with independent roots and dual-square scaling")


def check_triples():
    A, B = p + q + r, s + t + w
    a, b = wedge(A, 3), wedge(B, 3)
    R, Y = A+B, A+x*B
    S, T = wedge(R, 3)/a, wedge(Y, 3)/a
    h = b/a
    U, V = A.dual()*B, A*B.dual()
    assert S == one+h+U+h*V
    assert T == one+x**3*h+x*U+x**2*h*V
    d = x*(end(Y)-end(R))
    assert d == (x**2-x)*U+(one-x)*V
    assert (x**3*h+x)*S-(x*h+one)*T-x*h*d == (one-x)*(x**3*h**2-one)
    assert (x**3*h+x)*S-(x*h+one)*T != (one-x)*(x**3*h**2-one)
    print("PASS three plus three with both tensor orientations and the exact resultant")


def det(rows):
    value = zero
    for P in permutations(range(len(rows))):
        inv = sum(i > j for i, j in combinations(P, 2))
        term = prod((row[k] for row, k in zip(rows, P)), start=one)
        value += -term if inv % 2 else term
    return value


def compare(u, v, X, Y):
    return [
        [one, u, u*v, u+u*v+u**2*v],
        [one, one, one, one+u+u*v],
        [X*Y, Y, X, one+X**2*u+Y**2*u*v],
        [X*(X-Y)+v*Y*(Y-X), X*(one-Y)+u*v*X*Y*(Y-one),
         v*Y*(one-X)+u*v*X*Y*(X-one), zero],
    ]


def check_planes():
    A, B, C = p+q, r+s, t+w
    a, b, c = [wedge(L, 2) for L in [A, B, C]]
    u, v = b/a, c/b
    R, Y = A+B+C, A+x*B+y*C
    Z = compare(u, v, x, y)
    vec = [B*C/a, C*A/a, A*B/a, one]
    actual = [b*c*wedge(R.dual(), 2)/a, wedge(R, 2)/a, wedge(Y, 2)/a,
              c*x*y*(end(Y)-end(R))/a]
    for row, expected in zip(Z, actual):
        assert sum((j*k for j, k in zip(row, vec)), zero) == expected
    assert det([row[:3]+[g] for row, g in zip(Z, actual)]) == det(Z)
    print("PASS three planes, all four scaled rows and cofactors from six roots")
    # Specialize at degree zero. Also test character torsion, including y = x^(-1).
    assert det(compare(zero, zero, x, y)) == x*(x-one)*(y-one)
    poly = det(compare(p, q, x, y))
    assert all(i >= 0 and j >= 0 for i, j, *_ in poly)
    assert ListRing({m: c for m, c in poly.items() if m[:2] == (0, 0)}) == x*(x-one)*(y-one)
    cases = 0
    for k in range(2, 23):
        for i, j in product(range(1, k), repeat=2):
            vals = Counter()
            for m, coeff in poly.items():
                if m[:2] == (0, 0):
                    vals[(i*m[6]+j*m[7]) % k] += coeff
            assert vals[i] == 1+int((i+j) % k == 0)
            cases += 1
    assert not det(compare(zero, zero, x, one))
    print("PASS weight-zero coefficient for", cases, "cyclic character assignments")


def check_roots():
    # Close the six simple coroots under all simple reflections.
    edges = [(0, 2), (2, 3), (3, 4), (4, 5), (1, 3)]
    nbr = [[j for j in range(6) if (i, j) in edges or (j, i) in edges] for i in range(6)]
    todo = deque(tuple(int(i == j) for j in range(6)) for i in range(6))
    seen = set(todo)
    while todo:
        alpha = todo.popleft()
        for i in range(6):
            b = list(alpha)
            b[i] = sum(alpha[j] for j in nbr[i]) - b[i]
            if tuple(b) not in seen:
                seen.add(tuple(b))
                todo.append(tuple(b))
    pos = [a for a in seen if min(a) >= 0]
    assert len(seen) == 72 and len(pos) == 36
    assert Counter(a[1] for a in pos) == {0: 15, 1: 20, 2: 1}

    def coordinates(a):
        out = [-a[1]] * 3 + [0] * 3 + [-a[1]]
        for i, n in enumerate([0, 2, 3, 4, 5]):
            out[i] += a[n]
            out[i+1] -= a[n]
        assert sum(out[:6]) == 3*out[6]
        return tuple(out)

    assert {coordinates(a) for a in pos if a[1] == 1} == {
        tuple(-int(i in I) for i in range(6)) + (-1,) for I in combinations(range(6), 3)}
    assert [a for a in pos if a[1] == 2] == [(1, 2, 2, 3, 2, 1)]
    assert coordinates((1, 2, 2, 3, 2, 1)) == (-1,)*6 + (-2,)
    print("PASS E6 Levi, all 72 roots and the 20 plus 1 radical weights")


def check_involution():
    # Three distinct reciprocal-conjugate pairs. Their logarithmic moduli
    # are opposite on each pair. Give each position a cyclic twist.
    partner = (1, 0, 3, 2, 5, 4)
    logs = (1, -1, 2, -2, 4, -4)
    count = 0
    for twists in product(range(5), repeat=6):
        def valid():
            # The partner of a twisted position has the same twist.
            return {(partner[i], t) for i, t in enumerate(twists)} == set(enumerate(twists))
        if valid():
            assert all(twists[i] == twists[partner[i]] for i in range(6))
            assert all(sum(d for d, t in zip(logs, twists) if t == b) == 0
                       for b in set(twists))
            count += 1
    assert count == 125
    print("PASS reciprocal permutation and vanishing sums, 125 of 15625 labellings")


def check_weights():
    def tests(H):
        assert len(set(H)) == 6
        return tuple(all(6*sum(w) != j*sum(H) for w in combinations(H, j)) for j in (2, 3))
    for last, expected in [(7, (True, True)), (14, (True, True)), (5, (False, True)),
                           (8, (False, False))]:
        H = [0, 1, 2, 3, 4, last]
        assert tests(H) == tests([17-n for n in H]) == expected
    # r = 1 and x of order two. The pair identity gives no contradiction.
    def mod_two(L):
        vals = Counter()
        for m, c in L.items():
            vals[m[6] % 2] += c
        return {i: k for i, k in vals.items() if k}
    assert not mod_two((one-x)*(one-x**2))
    assert mod_two(one-x) == {0: 1, 1: -1}
    print("PASS weight examples, shift and sign, balanced torsion obstruction")


if __name__ == "__main__":
    check_pair()
    check_triples()
    check_planes()
    check_roots()
    check_involution()
    check_weights()
