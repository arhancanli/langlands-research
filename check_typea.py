"""Exact finite checks for the type A draft. Standard library only.

Finite phase grids do not certify a Haar-null assertion. Their exceptional
points are included to check which self twists can appear and which disappear.
"""

from collections import Counter
from itertools import combinations_with_replacement, product
from math import gcd


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def crosses():
    # The additive group C_12 acts on six orbits. In a length-r orbit the
    # generator transports by a shift of the 12-vector and a change of basis.
    # Compute the form on the whole orbit, and separately by a section.
    n = 12
    tests = 0
    wrong = 0
    for r in (1, 2, 3, 4, 6, 12):
        h = n//r

        def transport(l, i, vec):
            j = (i+l) % r
            step = (l + j*j - i*i) % n
            return j, tuple(vec[(k-step) % n] for k in range(n))

        def sample(seed, k):
            return {i: tuple((seed+v*(i+2)) % 11 - 5 for v in range(n))
                    for i in range(r) if (i+k) % 3 != 2}

        def total_at(y, field):
            out = [0]*n
            for i, vec in field.items():
                for l in range(n):
                    j, w = transport(l, i, vec)
                    if j == y:
                        for v in range(n):
                            out[v] += w[v]
            for l in range(0, n, r):
                require(tuple(out) == transport(l, y, out)[1], "invariance")
            return out

        for a, b in product(range(1, 7), repeat=2):
            u, v = sample(a, a), sample(2*b, b+1)
            pairing = 0
            for i, vec in v.items():
                for l in range(n):
                    j, w = transport(l, i, vec)
                    if j in u:
                        pairing += dot(u[j], w)
            for y in range(r):
                numerator = dot(total_at(y, u), total_at(y, v))
                require(numerator == h*pairing, "wrong orbit norm")
                wrong += int(numerator != h*h*pairing)
                tests += 1
    require(wrong > 0, "normalization control is vacuous")
    print("Orbit pairings:", tests, "incorrect full-stabilizer divisors detected:", wrong)


def centres():
    # H=(SL_n x SL_m)/diagonal mu_r. In the basis (1,-1),(0,r) of
    # characters of R, d^* sends (s,t) to (n*s,(n/r)*s+(m/r)*t).
    total = 0
    for n, m in product(range(2, 14), repeat=2):
        for r in range(1, gcd(n, m)+1):
            if n % r or m % r:
                continue
            N = n*m
            kernel = {(s, t) for s in range(0, N, m) for t in range(N)
                      if ((n//r)*s+(m//r)*t) % N == 0}
            require(len(kernel) == n*m//r, "central kernel size")
            require(all((m*t) % N == 0 for _, t in kernel), "block exponents")
            if (n, m, r) == (2, 2, 2):
                require(kernel == {(0, 0), (2, 2)}, "diagonal quotient")
                signs = set(product((1, -1), repeat=2))
                allowed = {(a, b) for a, b in signs if a*b == 1}
                independent = {(a, b) for a, b in signs if a == b == 1}
                require(allowed - independent == {(-1, -1)}, "lost coupled pair")
            total += 1
    print("Central quotient lattices:", total, "coupled sign test passed")


def grids():
    # An SL_2 degree family. In C_N, a and -a are exchanged by a nonzero
    # translation precisely at the two primitive fourth roots. At local
    # degree e these may be different from the global exceptions.
    count = 0
    hits = []
    for N in (4, 8, 12, 24, 48, 96, 192):
        sym = []
        for a in range(N):
            for e in range(1, 10):
                pair = tuple(sorted((e*a % N, -e*a % N)))
                shifts = [j for j in (0, N//2)
                          if tuple(sorted((x+j) % N for x in pair)) == pair]
                require((len(shifts) == 2) == (2*e*a % N == N//2), "phase exchange")
                if e == 1 and len(shifts) == 2:
                    sym.append(a)
                if a == N//4:
                    require(len(shifts) == 1 + e % 2, "local odd degree")
                count += 1
        require(sym == [N//4, 3*N//4], "global fourth roots")
        hits.append((len(sym), N))
    print("Degree grids:", count, "global exchange counts / sizes:", hits)


def matrix_product(x, y, q):
    a, b, c, d = x
    e, f, g, h = y
    return tuple(z % q for z in (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h))


def det(x):
    a, b, c, d = x
    return a*d-b*c


def inverse(x, q):
    a, b, c, d = x
    z = pow(det(x), -1, q)
    return tuple(i*z % q for i in (d, -b, -c, a))


def principal(q):
    # Reduce diagonal middle matrices mod 4. They may become singular.
    # The assertion used in the proof is an equality of products.
    units = [i for i in range(q) if gcd(i, q) == 1]
    group = [x for x in product(range(q), repeat=4) if gcd(det(x), q) == 1]
    ids = (1, 0, 0, 1)

    def mul(x, y):
        return matrix_product(x, y, q)

    inv = {x: inverse(x, q) for x in group}
    count = 0
    for a in group:
        require(mul(a, inv[a]) == ids, "inverse")
        for u in units:
            k = (u, 0, 0, 1)
            left = mul(mul(a, k), inv[a])
            for b in group:
                right = mul(mul(inv[b], k), b)
                for x in (left, right):
                    require(det(x) % q == u, "determinant change")
                    require(all((x0-x1) % gcd(q, u-1) == 0
                                for x0, x1 in zip(x, ids)), "wrong level")
                for i in (1, 2, 0):
                    g = mul(mul(a, (1, 0, 0, i)), b)
                    require(mul(left, g) == mul(g, right), "Cartan intersection")
                    count += 1
    print("Cartan products modulo", q, ":", count)


def strings():
    # c represents one of four distinct unitary types, t a monodromy
    # length, and d an Arthur length. Exponents are doubled.
    choices = list(product(range(4), (1, 2), range(1, 6)))

    def expand(rows):
        return Counter((c, t, k) for c, t, d in rows for k in range(1-d, d, 2))

    def recover(expanded):
        source = expanded.copy()
        result = []
        while source:
            top = max(k for c, t, k in source)
            biggest = [(c, t, k+1) for (c, t, k), mult in source.items()
                       if k == top for _ in range(mult)]
            result.extend(biggest)
            source.subtract(expand(biggest))
            require(min(source.values()) >= 0, "negative multiplicity")
            source = +source
        return sorted(result)

    seen = larger = 0
    for size in range(1, 4):
        for rows in combinations_with_replacement(choices, size):
            data = expand(rows)
            require(recover(data) == list(rows), "loss of monodromy or length")
            for shift in range(4):
                sym1 = sorted(((c+shift) % 4, t, d) for c, t, d in rows) == list(rows)
                sym2 = Counter({((c+shift) % 4, t, k): v
                                for (c, t, k), v in data.items()}) == data
                require(sym1 == sym2, "component group after shifting")
                if shift and sym1:
                    larger += 1
                seen += 1
    require(larger > 0, "no exceptional stabilizer tested")
    print("Local string and twist checks:", seen, "nonidentity symmetries:", larger)


def dual_numbers():
    # R=F_2[t]/t^3. Consider B of 2x2 matrices whose reduction modulo t
    # is upper triangular. The simple on the first coordinate is a
    # submodule but is absent from the head of the specialized column.
    def mulr(x, y):
        return (x*(y & 1) ^ (x << 1)*((y >> 1) & 1) ^ (x << 2)*(y >> 2)) & 7

    def mat(x, y):
        a, b, c, d = x
        e, f, g, h = y
        return (mulr(a, e) ^ mulr(b, g), mulr(a, f) ^ mulr(b, h),
                mulr(c, e) ^ mulr(d, g), mulr(c, f) ^ mulr(d, h))

    seen = 0
    for m in product(range(0, 8, 2), repeat=4):
        a, b, c, d = m
        tr = a ^ d
        delta = mulr(a, d) ^ mulr(b, c)
        polynomial = tuple(x ^ mulr(tr, y) ^ z
                           for x, y, z in zip(mat(m, m), m, (delta, 0, 0, delta)))
        require(polynomial == (0,)*4 and tr % 2 == 0 and delta % 4 == 0,
                "determinant equation")
        require(mat(mat(m, m), m) == (0,)*4, "kernel nilpotence")
        seen += 1
    linear = list(product(range(2), repeat=2))
    first = second = 0
    for x, y in linear[1:]:
        def quotient(i):
            for a, b, d in product(range(2), repeat=3):
                for r, s in linear:
                    if (x*(a*r+b*s)+y*d*s - (a, d)[i]*(x*r+y*s)) % 2:
                        return False
            return True
        first += quotient(0)
        second += quotient(1)
    require((first, second) == (0, 1), "subquotient vs quotient")
    print("Specialization over a length-three ring:", seen, "kernel elements, simple quotient test passed")


if __name__ == "__main__":
    crosses()
    centres()
    grids()
    principal(4)
    strings()
    dual_numbers()
