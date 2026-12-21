"""Independent matrix and boundary checks for consecutive Arthur strings.

The orbit matrix uses the Lie action on the entries of each arrow, with the
skew-symmetric Lie algebra at weight zero. Test the determinant in Z and
construct separate missing-factor witnesses in the prime field of order 1009.
"""
from itertools import product
from random import Random


def det(mat):
    # Fraction-free Gaussian elimination, with row pivoting.
    a = [row[:] for row in mat]
    n = len(a)
    assert all(len(row) == n for row in mat)
    if not n:
        return 1
    den = sign = 1
    for k in range(n-1):
        if not a[k][k]:
            pivot = next((j for j in range(k+1, n) if a[j][k]), None)
            if pivot is None:
                return 0
            a[k], a[pivot] = a[pivot], a[k]
            sign *= -1
        p = a[k][k]
        for row in a[k+1:]:
            b = row[k]
            for j in range(k+1, n):
                q, r = divmod(row[j]*p - b*a[k][j], den)
                assert not r
                row[j] = q
            row[k] = 0
        den = p
    return sign*a[-1][-1]


def proj(m, n):
    return [[int(i == j) for j in range(n)] for i in range(m)]


def gram(B, Q):
    C = [[sum(x*y for x, y in zip(row, col)) for col in zip(*Q)] for row in B]
    return [[sum(x*y for x, y in zip(row, col)) for col in B] for row in C]


def dims(lengths):
    start = (min(lengths)-1) % 2
    assert all(d%2 != start for d in lengths)
    return {h: sum(h in range(1-d, d, 2) for d in lengths)
            for h in range(start, max(lengths), 2)}


def point(a, rng=None):
    start = min(a)
    p = {}
    for h, n in a.items():
        if h == start:
            A = proj(n, n)
            if h == 1 and rng is not None:
                for i in range(n):
                    for j in range(i+1):
                        A[i][j] = A[j][i] = rng.randrange(-4, 5)
        else:
            A = proj(n, a[h-2])
            if rng is not None:
                A = [[rng.randrange(-4, 5) for _ in row] for row in A]
        p[h] = A
    return p


def orbit(a, p):
    # Each row of this matrix is an infinitesimal generator. Columns are
    # output coordinates. At weight zero act by E_ij - E_ji.
    ans = []
    for h, n in a.items():
        for i, j in product(range(n), repeat=2):
            if h == 0 and i >= j:
                continue
            row = []
            for k, A in p.items():
                if k == 0:
                    continue
                for s, line in enumerate(A):
                    for t in range(len(line)):
                        if k == 1 and s > t:
                            continue
                        b = 0
                        if k == h:
                            if s == i:
                                b += A[j][t]
                            if h == 1 and t == i:
                                b += A[s][j]
                        if k-2 == h:
                            if t == j:
                                b -= A[s][i]
                            if h == 0 and t == i:
                                b += A[s][j]
                        row.append(b)
            ans.append(row)
    return ans


def factors(a, p):
    # The proposed product, accumulating its contribution at each weight.
    delta = 1
    F = {}
    for h, n in a.items():
        Q = p[h] if h <= 1 else gram(p[h], Q)
        if h:
            F[h] = det(Q)
            delta *= det(p[h]) if n == a.get(h-2) else F[h]
    return delta, F


def matrix_tests():
    rng = Random(913507)
    prime = 1009
    root = next(r for r in range(prime) if (r*r+1) % prime == 0)
    cases = regular = singular = witnesses = largest = 0
    for offset in [1, 2]:
        for bits in product([False, True], repeat=5):
            ds = [offset+2*j for j, b in enumerate(bits) if b]
            if not ds:
                continue
            a = dims(ds)
            origin = point(a)
            assert factors(a, origin)[0] == 1
            scale = det(orbit(a, origin))
            assert scale % prime
            cases += 1
            for _ in range(6):
                p = point(a, rng)
                expected, _ = factors(a, p)
                M = orbit(a, p)
                largest = max(largest, len(M))
                actual = det(M)
                assert actual == scale*expected, (ds, actual, scale, expected)
                regular += bool(actual)
                singular += not actual
            for d in ds:
                if d == 1:
                    continue
                t = d-1
                p = point(a)
                if t == 1 or a[t] == a[t-2]:
                    p[t][-1][-1] = 0
                else:
                    p[t][-1][-1] = root
                delta, F = factors(a, p)
                assert not delta % prime and not det(orbit(a, p)) % prime
                assert [h for h in F if not F[h] % prime] == [t]
                witnesses += 1
    print(f"Lie orbit determinant over Z: {cases} label patterns, {regular} regular, "
          f"{singular} singular samples, largest matrix {largest} by {largest}")
    print(f"Separate boundary points over F_{prime}: {witnesses} terminal weights")


def costs(u, sp):
    return u*(u+1)//2 + (((u+1)//2)**2 if sp else (u//2)*(u//2+1))


def costs_and_labels():
    total = 0
    for is_sp in (True, False):
        for N in range(2 if is_sp else 3, 241, 2 if is_sp else 1):
            for u in range(1, N+1):
                m = N-costs(u, is_sp)
                if m < 0 or (not is_sp and N == 6 and u == 2):
                    break
                # Label encoded by (rank, sign, determinant bits, identity).
                # 0,1,2,3 among the character labels fix the quaternionic U.
                U = (2, -1, 0, -1)
                def chi(bits):
                    return (1, 1, bits, bits)
                A = [(j, U if (j%2 == is_sp) else chi(0)) for j in range(1, u+1)]
                assert sum(j*R[0] for j, R in A) == N-m
                if is_sp:
                    assert not m%2
                    A.extend((1, (2, -1, 0, i)) for i in range(m//2))
                else:
                    A.pop(0)
                    if u == 1:
                        chars = [[], [0], [0, 1, 2, 4, 8, 15], [1, 2, 3]][N%4]
                    elif m%4 == 1 and u >= 3:
                        A[1] = (3, chi(1))
                        chars = [0, 1]
                    else:
                        chars = [[0], [0, 1, 2, 4, 8, 15], [1, 2, 3], [0, 1, 2, 3]][m%4]
                    A.extend((1, chi(b)) for b in chars)
                    rest = m+1-len(chars)
                    assert rest >= 0 and not rest%4
                    A.extend((1, (2, 1, 1, i)) for i in range(rest//2))
                assert len(A) == len(set(A)) and max(j for j, _ in A) == u
                assert sum(j*R[0] for j, R in A) == N
                parity = 0
                for j, R in A:
                    if j%2:
                        parity ^= R[2]
                    assert R[1]*(-1)**(j-1) == (-1 if is_sp else 1)
                    if j > 1:
                        assert any(i == j-1 and U in (S,R) and
                                   any(X[0] == 1 and X[2] < 4 for X in (S,R))
                                   for i, S in A)
                assert parity == 0
                total += 1
    print(f"Dimension, signs, determinant and all adjacent labels through N=240: {total} cases")


def weight_tests():
    count = 0
    for D in range(1, 65):
        for d in range(1 + D%2, 65, 2):
            for h in range(1 if D%2 == 0 else 2, D, 2):
                # Enumerate the actual -1 cross terms in a tensor product.
                e = sum((j == -h) - (j == h) for j in range(1-D, D, 2)
                        if -1-j in range(1-d, d, 2))
                assert e == (d == h)
                count += 1
    print(f"Direct weight -1 tensor cancellation through length 64: {count} exponents")


if __name__ == "__main__":
    matrix_tests()
    weight_tests()
    costs_and_labels()
