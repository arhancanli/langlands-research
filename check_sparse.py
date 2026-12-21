"""Exact controls for the companion sieve and the two-scale interpolation.

Run with python3 -I. The bounds at infinity and automorphic inputs are outside
these tests. No probabilistic primality tests or floating point values are used.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, prod
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_grid import K, lower, mul, n, row  # noqa: E402

rng = Random(202612210130)
primes = (17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103)
pi = K((1, 2, 0, 0))
one = K.scalar(1)


def norm(a):
    """Norm via the quadratic step Q(zeta_8) / Q(i)."""
    a, b, c, d = a
    return (a*a-c*c+2*b*d)**2 + (2*a*c-b*b+d*d)**2


def powers(v, first=one):
    while True:
        yield first
        first *= v


def checks_algebra():
    assert prod((pi.auto(j) for j in [1, 3, 5, 7]), start=one) == K.scalar(17)
    powers_by_embedding = []
    for j in [1, 3, 5, 7]:
        iterator = powers(pi.auto(j))
        powers_by_embedding.append([next(iterator) for _ in range(10)])
    terms = []
    for e in product(range(10), repeat=4):
        if sum(e) < 10:
            terms.append(prod((v[i] for v, i in zip(powers_by_embedding, e)), start=one))
    assert len(terms) == comb(9+4, 4) == len(set(terms))
    for v in terms:
        assert norm(v.a) == (v * v.conj() * v.tau().sq()).a[0]
    print("Cyclotomic monomials through total degree 9, all distinct:", len(terms))
    w = row(0, 1, -1, 0)
    rejected = 0
    for _ in range(160):
        c = K(tuple(Q(rng.randint(1, 18), rng.randint(1, 20)) for _ in range(4)))
        left = mul(mul(n(1/c), lower(-c)), w)
        right = mul(row(-1/c, 0, 0, -c), lower(1/c))
        assert left == right
        if left != mul(row(-1/c, 0, 0, -c), lower(-1/c)):
            rejected += 1
    assert rejected == 160
    print("Finite vector identities, wrong lower sign rejected:", rejected)


def trunc(b, L):
    return sum((-1)**j * comb(b, j) for j in range(L+1))


def sieve_weights():
    checked = strict = bad_truncations = 0
    L = (2, 4, 6, 8)
    for counts in product(range(13), repeat=4):
        upper = [trunc(b, l) for b, l in zip(counts, L)]
        error = [comb(b, l) for b, l in zip(counts, L)]
        total = prod(upper)
        lower_bound = total - sum(e * prod(upper[:i]+upper[i+1:]) for i, e in enumerate(error))
        assert lower_bound <= int(not any(counts)) <= total
        strict += lower_bound < 0
        bad_truncations += total > int(not any(counts))
        checked += 1
    assert strict > 0 and bad_truncations > 0
    print("Bonferroni block combinations:", checked, "overcounts without the loss:", bad_truncations)


def displace(a, b, m):
    return norm((a[0]-b[0]-m, *(a[i]-b[i] for i in range(1, 4))))


def evaluate(coeffs, x):
    v = Q(0)
    for c in reversed(coeffs):
        v = x*v+c
    return v


def interpolate(samples, values):
    return sum(value*prod((y/(y-x) for y in samples if y != x), start=Q(1))
               for x, value in zip(samples, values))


def sieve_nodes():
    comparisons = roots = incorrect = samples = 0
    for trial in range(80):
        H = 2**rng.randint(5, 9)
        q = H*H
        t = 2**rng.randint(10, 70)
        t2 = rng.randrange(t+1, 2*t+1)
        d = next(v for j, v in enumerate(powers(pi, first=K.scalar(2))) if j == trial % 8)
        a, a2 = (tuple(int(u*v*q) for u in d.a) for v in (t, t2))
        b = tuple(rng.randint(-q, q) for _ in range(4))
        forbidden = {}
        for p in primes:
            z = {m for m in range(p) if not (displace(a, b, m)*displace(a2, b, m)) % p}
            assert len(z) <= 8
            roots += len(z)
            forbidden[p] = z
        degree = rng.randrange(2, 11)
        selected = []
        for i in range(1, degree+2):
            start = 2*i*H
            possible = [m for m in range(start, start+H)
                        if all(m % p not in z for p, z in forbidden.items())]
            assert possible, (trial, H, i)
            m = rng.choice(possible)
            for v in (a, a2):
                norm_target = displace(v, b, m)
                assert norm_target > 0 and all(norm_target % p for p in primes)
            selected.append(m)
            samples += 1
            incorrect += sum(any(displace(a2, b, r) % p == 0 for p in primes)
                             and all(displace(a, b, r) % p for p in primes)
                             for r in range(start, start+6))
        points = [Q(m, q) for m in selected]
        coeffs = [rng.randint(-30, 30) for _ in points]
        data = [evaluate(coeffs, x) for x in points]
        assert interpolate(points, data) == coeffs[0]
        # Exact defect for the first omitted monomial.
        degree1 = len(points)
        assert -interpolate(points, [x**degree1 for x in points]) == prod(-x for x in points)
        comparisons += 1
    assert incorrect > 0
    print("Simultaneous sieve grids:", comparisons, "common nodes:", samples,
          "forbidden residue counts:", roots, "one-scale mistakes:", incorrect)


def prime_removal():
    # Include zeros in the normalized spherical local weight.
    weights = (Q(1), Q(0), Q(-1, 3), Q(0), Q(1, 9), Q(1, 5))
    paths = zeros = 0
    for v in product(range(6), repeat=5):
        f = Q(7, 11)
        expected = prod((weights[a] for a in v), start=f)
        for order in [(0, 1, 2, 3, 4), (2, 0, 4, 3, 1), (4, 3, 2, 1, 0)]:
            factor, c = Q(1), list(v)
            for i in order:
                factor *= weights[c[i]]
                c[i] = 0
                assert expected == factor*prod((weights[a] for a in c), start=f)
            assert expected == factor*f
            paths += 1
            zeros += (expected == 0)
    print("Prime-removal paths:", paths, "including vanishing coefficients:", zeros)


if __name__ == "__main__":
    checks_algebra()
    sieve_weights()
    sieve_nodes()
    prime_removal()
