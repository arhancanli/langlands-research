"""Exact finite controls for the rank-two calculation and the split-bundle count."""
from itertools import product


def field(n, modulus):
    q = 1 << n

    def mul(a, b):
        u = 0
        while b:
            if b & 1:
                u ^= a
            a <<= 1
            if a & q:
                a ^= modulus
            b >>= 1
        return u

    k = range(q)
    for b in range(1, q):
        assert {mul(a, b) for a in k} == set(k)
    return k, mul


def test(n, modulus):
    k, m = field(n, modulus)
    q = len(k)

    def mm(a, b):
        return tuple(m(a[2*i], b[j]) ^ m(a[2*i+1], b[2+j])
                     for i in range(2) for j in range(2))

    def reduce_matrix(a):
        x, y, z, u = a
        return x ^ u, y, z

    checked = 0
    for a in k:
        g = (1, a, 0, 1)
        for matrix in product(k, repeat=4):
            t, v, w = reduce_matrix(matrix)
            assert reduce_matrix(mm(mm(g, matrix), g)) == (
                t, v ^ m(a, t) ^ m(m(a, a), w), w)
            x, y, z, u = matrix
            singular_translate = False
            for d in k:
                shifted = x ^ d, y, z, u ^ d
                if mm(shifted, shifted) == (0, 0, 0, 0):
                    singular_translate = True
                    break
            assert (t == 0) == singular_translate
            checked += 1

    # The cubics are y^2 z + yz^2 + x^3 and y^2 z + xyz + x^3 + z^3.
    # Check smoothness at the finite set of rational points and count them.
    # Squaring the H^2(O(-3)) generator then multiplying by the cubic
    # retains exactly terms with three negative exponents.
    counts = []
    for i in (0, 1):
        equation = [(0, 2, 1), (3, 0, 0)] + (
            [(1, 1, 1), (0, 0, 3)] if i else [(0, 1, 2)])
        survivor = [tuple(d - 2 for d in monomial) for monomial in equation
                    if all(d < 2 for d in monomial)]
        assert survivor == [(-1, -1, -1)] * i
        pts = 1
        for x, y in product(k, repeat=2):
            if m(y, y) ^ (m(x, y) if i else y) ^ m(x, m(x, x)) ^ i:
                continue
            assert (m(x, x) ^ (y if i else 0)) or (x if i else 1)
            pts += 1
        assert (q + 1 - pts) % 2 == i
        counts.append(pts)

    # Cech vector spaces with a one-dimensional kernel and cokernel.
    # D(v0,v1)=(v1,0), e=(0,1), Fe=(b,c). Vary b and the
    # representative of every Frobenius class, including nonzero scalings.
    trials = 0
    for b, c in product(k, repeat=2):
        nil = total = 0
        for t, w, v0, v1 in product(k, repeat=4):
            if (v1, 0) == (m(w, b), t ^ m(w, c)):
                nil += t == 0
                total += 1
        assert total == q*q
        assert nil == (q*q if c == 0 else q)
        trials += 1
    print("q", q, "conjugations", checked, "Frobenius systems", trials,
          "supersingular and ordinary point counts", *counts)


def degrees():
    count = 0
    for n in range(1, 6):
        for splitting in product(range(-3, 4), repeat=n):
            ds = [a-b for a in splitting for b in splitting]
            h0 = sum(max(d+1, 0) for d in ds)
            h1 = sum(max(-d-1, 0) for d in ds)
            assert h1-h0 == -n*n
            count += 1
    print("P1 endomorphism bundle splitting tests", count)


if __name__ == "__main__":
    for n, modulus in [(1, 3), (2, 7), (3, 11)]:
        test(n, modulus)
    degrees()
