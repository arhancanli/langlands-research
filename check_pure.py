"""Finite verification of the invariant differential identity for S_n.

Sparse polynomials have integer coefficients, including in the two unnormalized
symmetrizations. All differentiation is in x_1. The sign-reversed expansion
and modules artificially truncated at the top give independent controls.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, factorial, prod


def add(out, f, a=1):
    for k, x in f.items():
        out[k] = out.get(k, 0)+a*x
        if not out[k]:
            del out[k]


def mul(f, h):
    z = defaultdict(int)
    for k, x in f.items():
        for j, y in h.items():
            z[tuple(a+b for a, b in zip(k, j))] += x*y
    return {k: x for k, x in z.items() if x}


def deriv(f, j):
    return {(k[0]-j,)+k[1:]: x*factorial(k[0])//factorial(k[0]-j)
            for k, x in f.items() if k[0] >= j}


@lru_cache(maxsize=None)
def orbit(k):
    return set(permutations(k)), prod(factorial(m) for m in Counter(k).values())


def average_sum(f):
    z = defaultdict(int)
    for k, x in f.items():
        z[tuple(sorted(k))] += x
    return {j: x*orbit(k)[1] for k, x in z.items() if x for j in orbit(k)[0]}


def elementary(indices, r, n):
    return {tuple(int(i in subset) for i in range(n)): 1
            for subset in combinations(indices, r)}


def divide(f, p):
    """Exact multivariate division, lexicographic leading term, monic."""
    g = dict(f)
    q = {}
    top = max(p)
    while g:
        v = max(g)
        exp = tuple(a-b for a, b in zip(v, top))
        assert min(exp) >= 0
        q[exp] = g[v]
        add(g, mul({exp: g[v]}, p), -1)
    assert mul(p, q) == f
    return q


def verify(n):
    c = n-1
    G = factorial(n)
    mon = lambda j: {(j,)+(0,)*c: 1}
    p = {tuple(2*int(i == j) for i in range(n)): 1 for j in range(n)}
    power = mon(0)
    for _ in range(n):
        power = mul(power, p)
    tests = [mon(0), elementary(range(n), 1, n), p, mul(p, p),
             elementary(range(n), n, n)]
    if n >= 3:
        tests += [elementary(range(n), 2, n)]
    inside = [elementary(range(1, n), r, n) for r in range(c+1)]
    terms = errors = divisions = 0
    for f in tests:
        clean, wrong = {}, {}
        for a in range(2*n+1):
            h = deriv(f, 2*n-a)
            if not h:
                continue
            pm = mul(power, h)
            for j in range(c+1):
                base = deriv(pm, j)
                if not base:
                    continue
                quotient = divide(base, p)
                divisions += 1
                for r in range(c+1):
                    weight = (-1)**(j+r) * comb(c, j) * (-1)**a * comb(2*n, a)
                    mid = mul(p, average_sum(mul(mon(c-r), quotient)))
                    term = average_sum(deriv(mul(inside[r], mid), a+c-j))
                    add(clean, term, weight)
                    add(wrong, term, weight*(-1)**r)
                    terms += 1
        target = {}
        add(target, f, G**2 * factorial(c)*factorial(2*n)//n)
        assert clean == target, (n, f, clean, target)
        errors += int(wrong != target)
    assert n == 1 or errors > 0
    print("S", n, "group order", G, "orbit", n, "tests", len(tests),
          "terms", terms, "exact divisions", divisions, "wrong sign detected", errors)


def finite_cutoff():
    # On k[x]/x^n, differentiation of the chosen representatives is linear.
    # The top commutator has eigenvalue 1-n, so the Weyl relation fails.
    for n in range(1, 81):
        eigs = [(k+1 if k+1 < n else 0)-k for k in range(n)]
        assert eigs == [1]*(n-1)+[1-n] and sum(eigs) == 0
    print("Rejected all 80 finite truncations of the Weyl relation")


if __name__ == "__main__":
    for n in range(1, 6):
        verify(n)
    finite_cutoff()
