"""Direct controls for Spherical comparison for algebraic weights. Standard library only."""
from itertools import product, permutations
from fractions import Fraction
from math import comb, prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def lattices(p, a):
    """Column HNF for cyclic quotients of order p^a in rank two."""
    for i in range(a + 1):
        x, z = p**i, p**(a-i)
        for y in range(x):
            if x % p or y % p or z % p:
                yield (x, y, 0, z)


def outer(g, p):
    """Factor a nonzero rank-one reduction as a column times a row."""
    a, b, c, d = (x % p for x in g)
    assert (a*d-b*c) % p == 0
    if a or b:
        y = c * pow(a, -1, p) if a else d * pow(b, -1, p)
        return (1, y % p), (a, b)
    assert c or d
    return (0, 1), (c, d)


def mixed(p, a, b, k):
    """Pairs (g, g^(-1)h) meeting the two Cartan conditions, h=(p^(a+b-k),p^k)."""
    den, h, t = p**a, p**(a+b-k), p**k
    for g in lattices(p, a):
        x, y, _, z = g
        scaled = (z*h, -y*t, 0, x*t)
        if any(u % den for u in scaled):
            continue
        j = tuple(u // den for u in scaled)
        if all(u % p == 0 for u in j):
            continue
        assert j[0]*j[3] == p**b
        col, left = outer(g, p)
        right, row = outer(j, p)
        dot = (left[0]*right[0] + left[1]*right[1]) % p
        yield col, dot, row


def component(v, r, i, p):
    return pow(v[0], i, p) * pow(v[1], r-i, p) % p


def tree_counts(p, bound):
    """Unweighted walks on the (p+1)-regular tree at a fixed endpoint."""
    rows = [[1] + [0]*(bound+1)]
    for _ in range(bound):
        old = rows[-1]
        rows.append([(p+1)*old[1]] +
                    [old[j-1] + p*old[j+1] for j in range(1, bound+1)] + [0])
    return rows


def raw_gl2():
    tests = terms = killed = negative = 0
    for p in (2, 3, 5):
        walk = tree_counts(p, 12)
        for a, b in ((5, 5), (6, 5), (5, 6)):
            assert len(list(lattices(p, a))) == p**a+p**(a-1)
            D = a+b
            for k in range(D//2 + 1):
                data = list(mixed(p, a, b, k))
                terms += len(data)
                for r, s in product(range(p+2), repeat=2):
                    if (r-s) % (p-1):
                        continue
                    # Sym^r is taken as a polynomial representation.
                    sums = [[0]*(r+1) for _ in range(r+1)]
                    for col, dot, row in data:
                        f = pow(dot, s, p)
                        if not f:
                            continue
                        u = [comb(r, i)*component(col, r, i, p) for i in range(r+1)]
                        v = [component(row, r, j, p) for j in range(r+1)]
                        for i, x in enumerate(u):
                            if x:
                                for j, y in enumerate(v):
                                    sums[i][j] += f*x*y
                    # Independently evaluate T_1^D (1-T_2/T_1^2)^m by walks.
                    # Removing l central steps replaces the endpoint by p^(-l) h.
                    # Every path contributes its endpoint under the algebraic action.
                    m = int(r == 0) + int(s == 0)
                    def predict(number):
                        value = sum((-1)**l * comb(number, l) * walk[D-2*l][D-2*k]
                                    for l in range(min(k, number)+1)
                                    if not r or l == k)
                        return value % p
                    expected = predict(m)
                    for i, j in product(range(r+1), repeat=2):
                        actual = sums[i][j] % p
                        assert actual == (expected if i == j == 0 else 0), (
                            p, a, b, k, r, s, i, j, actual, expected)
                    tests += 1
                    killed += int(expected == 0)
                    negative += int(m and predict(m-1) != expected)
    assert negative > 0 and killed > 0
    print("GL2 full matrix comparisons", tests, "coset pairs before varying weights", terms)
    print("Zero matrices", killed, "omitted-factor failures", negative)


def minors(g, p):
    a, b, c, d, e, f, h, i, j = g
    return ((a*(e*j-f*i)-b*(d*j-f*h)+c*(d*i-e*h)) % p,
            (e*j-f*i) % p, j % p, 1)


def value(m, char, p):
    if not all(m):
        return 0
    return prod(pow(m[j]*pow(m[j+1], -1, p), a, p) for j, a in enumerate(char)) % p


def lower_ops():
    tests = bad = 0
    for p in (2, 3):
        num = 0
        chars = list(product(range(p-1), repeat=3))
        for g in product(range(p), repeat=9):
            if not minors(g, p)[0]:
                continue
            num += 1
            for j in range(2):
                pos = 3*j
                sw = g[:pos]+g[pos+3:pos+6]+g[pos:pos+3]+g[pos+6:]
                sm = minors(sw, p)
                row = []
                for u in range(p):
                    t = list(g)
                    for a in range(pos, pos+3):
                        t[a+3] += u*g[a]
                    row.append(minors(t, p))
                for char in chars:
                    left = sum(value(m, char, p) for m in row) % p
                    coeff = sum(pow(-pow(v, -1, p), char[j], p)*pow(v, char[j+1], p)
                                for v in range(1, p)) % p
                    assert left == coeff * value(sm, char, p) % p
                    tests += 1
                    bad += int(left != (-value(sm, char, p)) % p)
        assert num == prod(p**3-p**j for j in range(3))
    assert bad
    print("GL3 row identities", tests, "untwisted-scalar failures", bad)

def satake():
    count = total = wrong = 0
    p = 7
    for n in range(2, 7):
        pairs = [(i, j) for i in range(n) for j in range(i+1, n)]
        for gaps in product((0, 1), repeat=n-1):
            h = [sum(gaps[:i]) for i in range(n)]
            z = list(range(1, n+1))
            if sum(h) % 2:
                z[-1] = z[-2]
            beta = [p**(i+h[i])*z[i] for i in range(n)]
            a = [2*(n-1-i) + (i == 0) for i in range(n)]
            base = prod(beta[i]**a[i] for i in range(n))
            mac = Fraction(0)
            for w in permutations(range(n)):
                # Characteristic-zero sum before reduction. A common scale of
                # the beta variables cancels from every normalized term.
                u = [beta[i] for i in w]
                term = Fraction(prod(x**e for x, e in zip(u, a)), base)
                term *= Fraction(prod(p*u[i]-u[j] for i, j in pairs),
                                 prod(p*(u[i]-u[j]) for i, j in pairs))
                assert term.denominator % p
                inv = sum(w[i] > w[j] for i, j in pairs)
                assert term.numerator % (p**inv) == 0
                mac += term
                total += 1
            full = mac * prod(x**e for x, e in zip(z, a))
            residue = full.numerator * pow(full.denominator, -1, p) % p
            lead = prod(x**e for x, e in zip(z, a))
            expect = lead * prod(1-z[i+1]*pow(z[i], -1, p)
                                 for i, g in enumerate(gaps) if not g)
            assert residue == expect % p
            wrong += int(residue != lead % p)
            count += 1
    assert wrong > 0
    print("Rational Satake sums", count, "permutation terms", total, "uncorrected failures", wrong)


def euler():
    tests = trapped = 0
    # Cyclic lists of six degrees with alternating parity and zero padding
    # possible at the ends. A vertical piece supplies adjacent lengths.
    for dims in product(range(3), repeat=6):
        for chosen in (0, 1):
            horiz = [d if i % 2 == chosen else 0 for i, d in enumerate(dims)]
            for tors in ((0,)*6, dims, tuple(reversed(dims)), (2, 1, 1, 1, 0, 2)):
                special = [horiz[i]+tors[i]+tors[(i+1) % 6] for i in range(6)]
                val = sum((-1)**(i+chosen)*x for i, x in enumerate(special))
                assert val == sum(horiz)
                trapped += int(any(special) and not val)
                tests += 1
    assert trapped > 0
    print("Euler arrays", tests, "nonempty purely vertical arrays", trapped)


if __name__ == "__main__":
    raw_gl2()
    lower_ops()
    satake()
    euler()
