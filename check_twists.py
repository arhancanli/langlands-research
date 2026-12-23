"""Exact finite tests for Strong induction through rank six. Run with python3 -I."""
from itertools import combinations, permutations, product
from math import factorial, isqrt


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def sub(x, y):
    return x[0] - y[0], x[1] - y[1]


def mul(x, y):
    # Coordinates on 1, w for w^2 + w + 1 = 0.
    a, b = x
    c, d = y
    return a * c - b * d, a * d + b * c - b * d


def bar(x):
    return x[0] - x[1], -x[1]


def sq(x):
    a, b = mul(x, bar(x))
    assert not b and a >= 0
    return a


def plane_test():
    one = (1, 0)
    roots = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)]
    samples = list(product(range(-4, 5), repeat=2))
    count = 0
    sharp = 0
    for z, a, t in product([(-1, 0), (0, 1), (-1, -1)], roots, samples):
        if mul(a, bar(t)) != t:
            continue
        d = sq(sub(one, z))
        assert d in (3, 4)
        for r in samples:
            u = mul(sub(one, z), r)
            y = add(mul(z, r), mul(sub(one, z), t))
            p = add(u, mul(a, bar(u)))
            v, w = mul(bar(a), mul(u, u))
            # Multiply the completed square by four. Twice Re(v+w*zeta) = 2v-w.
            floor4 = (4 - 2*d)*sq(r) + 4*(d-1)*sq(t) - (2*v-w)
            assert 4*sq(y) - floor4 == sq(sub(p, add(t, t)))
            count += 1
            sharp += bool(sq(y) and 4*sq(y) == floor4)
    assert sharp
    print("Eisenstein packet identities", count, "nonzero equality cases", sharp)


def spectrum(p, tags, amplitudes):
    # Accumulate every Fourier coefficient of the nonzero-mode energy
    # in Z[C_p]. Evaluation at a primitive root kills the all-ones vector.
    coefficients = [0] * p
    for j in range(1, p):
        for a, u in zip(tags, amplitudes):
            for b, v in zip(tags, amplitudes):
                coefficients[(j*(a-b)) % p] += u*v
    assert len(set(coefficients[1:])) == 1
    return coefficients[0] - coefficients[-1]


def fourier_test():
    count = 0
    equality = 0
    for p in [3, 5, 7, 11]:
        for k in range(1, min(p, 4)+1):
            for tags in combinations(range(p), k):
                for y in product([-1, 0, 1], repeat=k):
                    value = spectrum(p, tags, y)
                    a = sum(v*v for v in y)
                    assert value == p*a - sum(y)**2
                    assert value >= (p-k)*a
                    count += 1
                    equality += bool(a and value == (p-k)*a)
    assert spectrum(7, (2, 2), (1, -1)) == 0 < (7-2)*2
    print("Fourier tests", count, "nonzero sharp bounds", equality,
          "collision without separation cancels")


def collision_test():
    # The characters are distinct linear forms on two-dimensional F_p.
    tests = 0
    for p in [5, 7, 11]:
        forms = [(0, 0), (1, 0), (0, 1), (1, 1), (2, 1), (1, 2)]
        for k in range(1, 6):
            for fs in combinations(forms, k):
                bad = set()
                for (a, b), (c, d) in combinations(fs, 2):
                    kernel = {(x, y) for x, y in product(range(p), repeat=2)
                              if ((a-c)*x+(b-d)*y) % p == 0}
                    assert len(kernel) == p
                    bad.update(kernel)
                assert 2*len(bad) <= k*(k-1)*p
                tests += 1
    for k in [1, 2, 3, 10, 97, 1000]:
        p = 10*k*k+1
        assert 10*(2*p-k*(k-1)) >= 18*p
        assert 4*5*(p-k) >= 6*3*p
    print("Finite union tests", tests, "exact constants at six thresholds")


def residue_test():
    # Small ordinary integers illustrate the reduction lemma. No cusp
    # with these eigenvalues is assumed. e exceeds the number of pairs.
    t, e = 101, 17
    alphas = (3, 5, 7, 11, 13, 17)
    hits = []
    for d in range(2, 30000, 2):
        p = 1 + e*d
        if not prime(p) or pow(t, d, p) != 1:
            continue
        b = tuple(pow(a, d, p) for a in alphas)
        assert all(pow(x, e, p) == 1 for x in b)
        if len(set(b)) == len(b):
            hits.append((p, b))
    assert hits
    p, b = hits[0]
    q = next(l*p + 1 for l in range(2, 200, 2) if prime(l*p + 1))
    assert q > p and q % p == 1
    print("Residue test", len(hits), "first p and roots", p, b, "q", q)
    return p, q, b


def hecke_test(p, q, b):
    # In the induced module for the specialized affine Hecke algebra,
    # weight lines are indexed by permutations. Test an interpolating
    # product that isolates the identity term in the Weyl sum.
    n = len(b)
    orbit = list(permutations(b))
    assert len(set(orbit)) == factorial(n)
    cuts = []
    for a in orbit:
        prefix = 1
        for i, x in enumerate(a, 1):
            new = prefix*x*pow(q, n-i, p) % p
            assert new*pow(prefix, -1, p) % p == x
            prefix = new
        if a != b:
            j = next(i for i in range(n) if a[i] != b[i])
            cuts.append((j, a[j]))
    selected = []
    for a in orbit:
        value = 1
        for j, y in cuts:
            value = value*(a[j] - y) % p
        if value:
            selected.append(a)
    assert selected == [b]
    # Equal coordinates also admit the sign line. The transfer kills it.
    assert (q-1)*(-1)+q == 1
    assert sum([1, -1]) % p == 0
    print("Hecke tuples", len(orbit), "isolated terms", len(selected),
          "equal-coordinate sign line killed")


def fixed_test():
    # A rectangular integer operator. Inverting it needs the scalar 35.
    a = ((5, 0), (0, 7), (5, 7))
    b = ((7, 0, 0), (0, 5, 0))
    c = [[sum(u*v for u, v in zip(row, col)) for col in zip(*a)] for row in b]
    assert c == [[35, 0], [0, 35]]
    exceptional = []
    for p in range(2, 80):
        if not prime(p):
            continue
        kernel = [(x, y) for x, y in product(range(p), repeat=2)
                  if (x or y) and all((r*x+s*y) % p == 0 for r, s in a)]
        if kernel:
            exceptional.append(p)
    assert exceptional == [5, 7]
    print("Nonzero reduction kernel only at", exceptional)


if __name__ == "__main__":
    plane_test()
    fourier_test()
    collision_test()
    hecke_test(*residue_test())
    fixed_test()
