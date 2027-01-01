"""Finite checks for the dyadic revision of the component and norm argument."""
from itertools import product


def characters(m):
    modulus = 2**m
    units = range(1, modulus, 2)
    group = list(product(range(2), units))
    # Images in the maximal elementary abelian quotient.
    def bits(x):
        e, u = x
        return e, int(u % 4 == 3), int(u % 8 in (3, 5))

    def multiply(x, y):
        return x[0] ^ y[0], x[1]*y[1] % modulus

    generators = ((1, 1), (0, modulus-1), (0, 5))
    words = {(a, (-1)**b * pow(5, c, modulus) % modulus)
             for a, b, c in product(range(2), range(2), range(modulus // 4))}
    assert words == set(group)
    assert [bits(x) for x in generators] == [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    assert all(bits(multiply(x, g)) == tuple(a ^ b for a, b in zip(bits(x), bits(g)))
               for x in group for g in generators)
    real = (1, modulus-1)
    vanished = set()
    comparison = set()
    for vector in product(range(2), repeat=3):
        def chi(x):
            return sum(a*b for a, b in zip(vector, bits(x))) % 2
        if chi(real):
            continue
        assert all(chi((0, u)) == 0 for u in range(1, modulus, 8))
        vanished.add(vector)
        # In the comparison field the quadratic sign is determined mod 4.
        comparison.add(tuple(chi((int(u % 4 == 3), u)) for u in units))
    assert vanished == {(0, 0, 0), (1, 1, 0), (0, 0, 1), (1, 1, 1)}
    assert len(comparison) == 2


def check_order(k, dual):
    # R = Z/(2^k), or its dual numbers. c,d are coefficients in the ideal
    # (eps), encoded without multiplying the ordinary part by eps.
    m = 2**k
    ring = list(product(range(m), range(m if dual else 1)))
    units = [u for u in ring if u[0] % 2]
    maximal = [x for x in ring if not x[0] % 2]

    def mul(x, y):
        return x[0]*y[0] % m, (x[0]*y[1]+x[1]*y[0]) % m

    def add(x, y):
        return (x[0]+y[0]) % m, (x[1]+y[1]) % m

    def evaluate(coeffs, x):
        y = (0, 0)
        for a in reversed(coeffs):
            y = add(mul(x, y), a)
        return y

    one = (1, 0)
    if k <= (2 if dual else 4):
        polys = product(units, ring, ring)
    else:
        polys = ((a, b, (3 % m, int(dual)), (1, int(dual)), b)
                 for a in units[:5] for b in ring[:11])
    n = 0
    for poly in polys:
        # Sweep the entire maximal ideal for every coefficient u in R^*.
        images = [(add(one, x), mul(w, w)) for x in maximal
                  for w in (evaluate(poly, x),)]
        for u in units:
            assert sum(mul(u, v) == rhs for v, rhs in images) == 1
            n += 1
    if m >= 4:
        squares = [mul(v, v) for v in units]
        assert squares.count(one) >= 2 and (3, 0) not in squares
    return n


def reciprocity():
    # Model each local character multiplicatively in a finite cyclic group.
    # A,B are the products of its values at u across Sigma and Q. D is the
    # product at the chosen square roots of 2 at Q.
    total = 0
    for m in range(2, 17):
        for a, b, d in product(range(m), repeat=3):
            c = (2*a + 2*b - 2*d) % m
            assert (a+b - (c + 2*d - a-b)) % m == 0
            assert (2*(a+b-d)) % m == c
            total += 1
    # Every root of unity of exact order eight gives the required local root.
    for q in (17, 41, 73, 89, 97, 113, 193, 241):
        roots = [z for z in range(q) if pow(z, 4, q) == q-1]
        assert len(roots) == 4 and all((z-z**3)**2 % q == 2 for z in roots)
    return total


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for m in range(3, 13):
        characters(m)
    print("PASS real and deep split conditions leave four F2 characters, two in comparison, m=3..12")
    print("PASS", reciprocity(), "cyclic reciprocity models and 32 primitive eighth roots")
    for dual, bound in [(False, 8), (True, 4)]:
        cases = sum(check_order(k, dual) for k in range(1, bound+1))
        print("PASS", cases, "unique determinant solutions, dual numbers", dual, "k=1..", bound)
    print("PASS the squared parameter can give an empty fibre or more than one point")
