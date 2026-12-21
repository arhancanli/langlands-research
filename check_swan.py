"""Independent exact controls for swan.tex. Run with python3 -I check_swan.py."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod


def monodromy():
    """One tame Jordan chain with Frobenius eigenvalues a/q^j."""
    tested = 0
    for q, a, n, X in product((2, 3, 5, 8, 9), (-5, -2, 3, 7),
                              range(1, 10), (F(1, 13), F(11, 19), F(17))):
        spectrum = [F(a, q**j) for j in range(n)]
        eul = lambda x: prod(1 - w*x for w in spectrum)
        dual = lambda w: 1 - 1/(q*X*w)
        bare = eul(X)/prod(map(dual, spectrum))
        wd = prod(-X*w for w in spectrum[:-1])*(1-X*spectrum[-1])/dual(spectrum[0])
        reduced = prod(-q*w for w in spectrum)*X**n*eul(X)/eul(q*X)
        assert bare == wd == reduced
        tested += 1
    # Dropping the WD epsilon correction changes the value.
    assert prod(-F(2, 5)*w for w in (7, F(7, 3))) != 1
    print("monodromy cancellation and normalized formula", tested)


def multisets():
    types = [(d, b, k) for d in range(1, 10) for b in range(6) for k in range(2)]
    groups = Counter()
    for_n = Counter()
    def visit(parts, j, n, B):
        if n >= 2:
            r = n//2
            small = tuple(x for x in parts if x[0] <= r and x[1] <= B)
            large = tuple(x for x in parts if x not in small)
            assert len(large) <= 1
            if large:
                ((d, t, _),) = large
                assert d == n-sum(x[0] for x in small)
                assert t == B-sum(x[1] for x in small)
                assert d < 3 or B == 0 or d*B > 2*t
                assert (d//2)*2*t < d*(B+1)
            groups[n, B, small] += 1
            for_n[n] += 1
        for k in range(j, len(types)):
            x = types[k]
            if n+x[0] > 9:
                break
            if B+x[1] <= 5:
                visit(parts+(x,), k, n+x[0], B+x[1])
    visit((), 0, 0, 0)
    # With exactly two tags per (degree, Swan), ambiguous groups are pairs.
    assert max(groups.values()) == 2
    print("summand multisets", sum(for_n.values()), "test signatures", len(groups),
          "two possible final labels", sum(v == 2 for v in groups.values()))


def f8():
    """F8 = F2[X]/(X³+X+1), exact order-seven Gauss sums in Z[T]/Phi_7."""
    def mul(a, b):
        z = 0
        while a:
            if a & 1:
                z ^= b
            a >>= 1
            b <<= 1
            if b & 8:
                b ^= 11
        return z
    def tr(x):
        xx = mul(x, x)
        return x ^ xx ^ mul(xx, xx)
    orbit = [1]
    for _ in range(6):
        orbit.append(mul(2, orbit[-1]))
    assert set(orbit) == set(range(1, 8))
    assert mul(orbit[-1], 2) == 1
    def gauss(j):
        out = [0]*7
        for k, x in enumerate(orbit):
            out[j*k % 7] += (-1)**tr(x)
        return tuple(v - out[6] for v in out[:6])
    g, h = gauss(1), gauss(3)
    assert g == gauss(2) == gauss(4)
    assert h == gauss(5) == gauss(6) and h != g
    assert (1+2+4) % 7 == (3+5+6) % 7 == 0
    gh = [sum(g[i]*h[j] for i,j in product(range(6), repeat=2)
              if (i+j)%7 == k) for k in range(7)]
    assert [v-gh[6] for v in gh[:6]] == [8,0,0,0,0,0]
    print("F8 tame GL3, trace", [tr(x) for x in orbit], "Gauss factors", g, h,
          "product 8; swapping cancels")


def digits_and_roots():
    # Places 0,1 have the same residue field, place 2 has degree 2
    # over the same rational prime. Place 3 is over another prime.
    p = [2,2,2,3]
    f = [1,1,2,1]
    B = [0,1,0,1]
    M = 2 + sum(t*b for t,b in zip(f,B))
    ell = 257
    assert M**len(f) < ell and all(ell % j for j in range(2,17))
    phases = [M**i for i in range(len(f))]
    def weighted(x):
        return tuple(sum(f[i]*x[i] for i,q in enumerate(p) if q == r) for r in (2,3))
    def encode(x):
        return sum(u*t*b for u,t,b in zip(phases,f,x)) % ell
    candidates = [x for x in product(range(M),repeat=4) if weighted(x) == weighted(B)]
    assert len(candidates) == 2
    assert [list(x) for x in candidates if encode(x) == encode(B)] == [B]
    # Rational angles with repeated roots, including a pair from a quadratic.
    roots = [[F(0), F(0)], [F(0), F(1,3)], [F(0), F(1,2)], [F(0)]]
    shifted = [(p[i], (a-F(phases[i], ell)) % 1) for i,R in enumerate(roots) for a in R]
    possible = {}
    for i,q in enumerate(p):
        for j,r in enumerate(p):
            if q == r:
                for a in roots[j]:
                    key = (q,(a-F(phases[i],ell)) % 1)
                    assert key not in possible or possible[key] == i
                    possible[key] = i
    decoded = [Counter() for _ in p]
    for q,z in shifted:
        i = possible[q,z]
        decoded[i][(z+F(phases[i],ell)) % 1] += 1
    assert decoded == list(map(Counter,roots))
    assert Counter(roots[0]+roots[1]) == Counter(roots[1]+roots[0]) and roots[0] != roots[1]
    # Choosing a forbidden prime permits collisions for the two weights 1 and M.
    assert (F(0)-F(1,ell))%1 == (F(M-1,ell)-F(M,ell))%1
    print("two-equation labels", len(p), "places", len(shifted),
          "roots; repeated roots, hidden swap and forbidden-order controls passed")


if __name__ == "__main__":
    monodromy()
    multisets()
    f8()
    digits_and_roots()
