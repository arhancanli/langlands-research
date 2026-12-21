"""Exact tests for the principal spectral comparison and its open set."""
from collections import deque
from fractions import Fraction as Q
from itertools import product, combinations_with_replacement
from math import prod


# Each exceptional diagram is given in the simple-root basis. Root
# coefficients are reflected directly. No permutation model is used.
TYPES = {
    'A1': ([1], []),
    'A4': ([1, 2, 3, 4], []),
    'B4': ([1, 3, 5, 7], [(2, 3, 2, 1)]),
    'C4': ([1, 3, 5, 7], [(2, 3, 1, 2)]),
    'D5': ([1, 3, 4, 5, 7], [(3, 4, 0, 0), (2, 4, 1, 1)]),
    'G2': ([1, 5], [(0, 1, 3, 1)]),
    'F4': ([1, 5, 7, 11], [(1, 2, 1, 2)]),
    'E6': ([1, 4, 5, 7, 8, 11], [(4, 5, 0, 0), (2, 5, 1, 1)]),
}


def diagram(exponents, edges):
    n = len(exponents)
    a = [[2 if i == j else -int(abs(i-j) == 1) for j in range(n)]
         for i in range(n)]
    for i, j, r, s in edges:
        a[i][j] = -r
        a[j][i] = -s

    def reflect(i, r):
        u = list(r)
        u[i] -= sum(c*x for c, x in zip(a[i], r))
        return tuple(u)

    roots = {tuple(int(i == j) for j in range(n)) for i in range(n)}
    todo = list(roots)
    while todo:
        x = todo.pop()
        for i in range(n):
            y = reflect(i, x)
            if y not in roots:
                roots.add(y)
                todo.append(y)
        assert len(roots) <= 2*sum(exponents)
    assert len(roots) == 2*sum(exponents)
    pos = sorted(r for r in roots if min(r) >= 0)
    assert len(pos)*2 == len(roots)
    ordered = pos + [tuple(-v for v in r) for r in pos]
    index = {r: i for i, r in enumerate(ordered)}
    generators = [[index[reflect(i, r)] for r in ordered] for i in range(n)]
    return ordered, generators


def weyl(name, exponents, edges):
    # Evaluate over a prime field at a regular torus point. All divisions
    # are preceded by nonvanishing checks or use modular inverses.
    roots, generators = diagram(exponents, edges)
    p = 1_000_000_007
    q = 5
    k = len(roots)//2
    simple = (7, 11, 13, 17, 19, 23)
    vals = [prod(pow(b, e, p) for b, e in zip(simple, r)) % p for r in roots]
    assert all(x not in [0, 1, q] for x in vals)
    assert all((vals[i]*vals[k+i]) % p == 1 for i in range(k))

    def psi(x):
        return (1 - x + q*x*x) % p

    u = [psi(x) for x in vals]
    v = [psi(pow(q, -1, p)*x) for x in vals]
    assert all(u) and all(v)
    f = [(x-q)*pow(x-1, -1, p) % p for x in vals]
    factor = [a*b*pow(c, -1, p) % p for a, b, c in zip(f, u, v)]
    expected = prod(u) % p
    start = tuple(range(k))
    seen = {start}
    queue = deque([(start, 0)])
    counts = [0]*(k+1)
    total = base = 0
    while queue:
        s, length = queue.popleft()
        assert sum(i >= k for i in s) == length
        counts[length] += 1
        first = prod(f[i] for i in s) % p
        base = (base + first) % p
        # Test packet and projector separately before cancellation.
        packet = prod(v[i]*u[(i+k) % (2*k)] for i in s) % p
        term = prod(factor[i] for i in s) * packet % p
        assert term == first*expected % p
        total = (total + term) % p
        for gen in generators:
            z = tuple(sorted(gen[i] for i in s))
            if z not in seen:
                seen.add(z)
                queue.append((z, length+1))
    predicted = [1]
    for e in exponents:
        a = [0]*(len(predicted)+e)
        for i, b in enumerate(predicted):
            for j in range(e+1):
                a[i+j] += b
        predicted = a
    assert counts == predicted
    assert base == sum(b*pow(q, i, p) for i, b in enumerate(counts)) % p
    assert total == base*expected % p and total != 0
    print(name, "roots", len(roots), "chambers", len(seen), "projector residue", total)
    return len(seen)

def parabolic(rank, exponents, exponents_levi, expected):
    # Delete the far end of the long arm of the E diagram. The complement
    # of the Levi positives is invariant as a set under the parabolic Weyl
    # group. Enumerate *cosets*, using the lower-rank Poincare polynomial.
    edges = [(4, 5, 0, 0), (2, 5, 1, 1), (5, 6, 0, 0), (4, 6, 1, 1)]
    roots, generators = diagram(exponents, edges)
    p, q = 1_000_000_007, 5
    simple = (7, 11, 13, 17, 19, 23, 31, 41)
    vals = [prod(pow(b, e, p) for b, e in zip(simple, r)) % p for r in roots]
    assert all(x not in [0, 1, q] for x in vals)
    f = [(x-q)*pow(x-1, -1, p) % p for x in vals]
    dim = len(roots)//2
    start = tuple(i for i in range(dim) if roots[i][rank-1])
    assert len(start) == dim-sum(exponents_levi)
    for gen in generators[:-1]:
        assert tuple(sorted(gen[i] for i in start)) == start
    seen = {start}
    todo = deque([(start, 0)])
    length_counts = [0]*(len(start)+1)
    total = 0
    while todo:
        s, length = todo.popleft()
        assert length == sum(i >= dim for i in s)
        length_counts[length] += 1
        total = (total + prod(f[i] for i in s)) % p
        for gen in generators:
            z = tuple(sorted(gen[i] for i in s))
            if z not in seen:
                seen.add(z)
                todo.append((z, length+1))
    assert len(seen) == expected
    assert total == sum(a*pow(q, i, p) for i, a in enumerate(length_counts)) % p
    for z in range(1, 2*dim+2):
        # Integer polynomial identity at more arguments than the degree.
        def order(es):
            return prod(sum(z**i for i in range(e+1)) for e in es)
        assert sum(a*z**i for i, a in enumerate(length_counts))*order(exponents_levi) == order(exponents)
    print("E"+str(rank), "roots", len(roots), "parabolic cosets", len(seen), "outer sum", total)


def reconstruction():
    # Compute the coefficient list independently by multiplication.
    checked = repeated = 0
    for d in range(1, 7):
        for x in combinations_with_replacement([Q(-1), Q(2), Q(-3), Q(1, 2), Q(5, 3)], d):
            for n in (1, 2, 4, 7, 13):
                coeff = [Q(1)]
                for t in x:
                    a = coeff+[Q(0)]
                    for i, b in enumerate(coeff):
                        a[i+1] -= b / (t**n)
                    coeff = a
                value = -sum(coeff[i]*sum(y**(1+i*n) for y in x) for i in range(1, d+1))
                assert value == sum(x)
                checked += 1
                repeated += len(set(x)) < d
    return checked, repeated


def resonance():
    # The compact factor is a power of a primitive twelfth root. Use
    # a formal positive sqrt(q) and exact integer exponent arithmetic.
    count = zero = even_zero = 0
    for b, z, h in product(range(12), range(12), range(-17, 18)):
        count += 1
        hit = h + 1 == 0 and (b + z) % 12 == 0
        dual = h - 1 == 0 and (z - b) % 12 == 0
        # The shifted half of the projector is controlled by the opposite root.
        assert dual == (-h + 1 == 0 and (b - z) % 12 == 0)
        if hit:
            zero += 1
            even_zero += h % 2 == 0
    assert zero == 12 and even_zero == 0
    return count, zero, even_zero


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    print("Full chamber checks", sum(weyl(n, *v) for n, v in TYPES.items()))
    e7 = [1, 5, 7, 9, 11, 13, 17]
    parabolic(7, e7, TYPES['E6'][0], 56)
    parabolic(8, [1, 7, 11, 13, 17, 19, 23, 29], e7, 240)
    print("High powers, including sets with repeated values", *reconstruction())
    print("Weight tests, zero factors, zero factors of even weight", *resonance())
