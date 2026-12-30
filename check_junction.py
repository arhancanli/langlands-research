"""Exact finite controls for Common components of crystalline Frobenius graphs."""
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from math import comb, prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def multiply(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(r, c)) for c in cols] for r in a]


def power(a, f):
    assert f >= 1
    if f == 1:
        return a
    h = power(a, f//2)
    g = multiply(h, h)
    return multiply(a, g) if f % 2 else g


def elementary(a):
    """Newton identities over Z, without factoring the characteristic polynomial."""
    n = len(a)
    e = [1]
    t = [0]
    b = a
    for i in range(1, n+1):
        if i > 1:
            b = multiply(b, a)
        t.append(sum(b[j][j] for j in range(n)))
        v = sum((-1)**(j-1)*t[j]*e[i-j] for j in range(1, i+1))
        assert v % i == 0
        e.append(v//i)
    return tuple(e)


def symmetric(p, x, length):
    """On e1^(l-1-j)e2^j the columns are (x e1 + e2)^(l-1-j) (-p e1)^j."""
    return [[comb(length-1-j, i)*x**(length-1-j-i)*(-p)**j
             if i+j < length else 0 for j in range(length)] for i in range(length)]


@lru_cache(None)
def coefficients(p, x, length, f):
    a = symmetric(p, x, length)
    return elementary(power(a, f))


def stair(d):
    return d*(d-1)//2


def block_tests():
    count = powers = 0
    for p in (3, 5, 7):
        for x in range(p):
            for length in range(1, 13):
                for f in (1, 2, 3, p, p+1):
                    e = coefficients(p, x, length, f)
                    for d, value in enumerate(e):
                        den = p**(stair(d)*f)
                        assert value % den == 0
                        assert value//den % p == pow(x, f*d*(length-d), p)
                        powers += 1
                    count += 1
    print("Symmetric matrix powers", count, "normalized coefficients", powers)


def patterns(n):
    for mask in range(1 << (n-1)):
        cuts = [0]+[i+1 for i in range(n-1) if mask & (1 << i)]+[n]
        yield cuts, list(zip(cuts, cuts[1:]))


def convolve(a, b):
    v = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            v[i+j] += x*y
    return v


def composed(p, x, blocks, f):
    e = [1]
    theory = [1]
    scale = 1
    for i, (a, end) in enumerate(blocks):
        length = end-a
        twist = i % (p-1)+1
        v = coefficients(p, x, length, f)
        e = convolve(e, [value*(twist*p**a)**(d*f) for d, value in enumerate(v)])
        theory.extend(scale * (twist**d * x**(d*(length-d)))**f % p
                      for d in range(1, length+1))
        scale = scale * twist**(f*length) % p
    result = []
    for d, value in enumerate(e):
        den = p**(f*stair(d))
        assert value % den == 0
        result.append(value//den % p)
    assert result == theory
    return result


def contact_tests():
    num = total = separated = 0
    for n in range(1, 10):
        for cuts, blocks in patterns(n):
            num += 1
            # Distinct exponent vectors in the Laurent ring on X and the twists.
            z = [(i, (end-a)+1-2*d) for i, (a, end) in enumerate(blocks)
                 for d in range(1, end-a+1)]
            assert len(set(z)) == n
            for p in (3, 5):
                for x in range(p):
                    base = composed(p, x, blocks, 1)
                    for f in (1, 2, p, p+1):
                        res = composed(p, x, blocks, f)
                        assert [d for d, v in enumerate(res) if v] == (
                            cuts if x == 0 else list(range(n+1)))
                        assert all(y == pow(v, f, p) for v, y in zip(base, res))
                        total += 1
                        separated += int(len({(i, f*j) for i, j in z}) == n)
    assert separated == total
    print("Contact patterns", num, "direct sums with powers", total)

def companion(e):
    n = len(e)-1
    return [[(-1)**j * e[j+1] for j in range(n)]] + [
        [int(i == j+1) for j in range(n)] for i in range(1, n)]


def restriction_tests():
    num = higher = mistakes = collisions = 0
    for p in (3, 5, 7):
        for n in range(2, 6):
            for gaps in product((1, 2), repeat=n-1):
                slopes = [sum(gaps[:i]) for i in range(n)]
                H = [sum(slopes[:i]) for i in range(n+1)]
                for bits in product((0, p-1), repeat=n-1):
                    unit = p-1
                    v = [1]+list(bits)+[2]
                    e = [(unit*p)**h * u for h, u in zip(H, v)]
                    a = companion(e)
                    assert elementary(a) == tuple(e)
                    for f in (2, p, p+1):
                        beta = elementary(power(a, f))
                        for d, h in enumerate(H):
                            den = p**(f*h)
                            assert beta[d] % den == 0
                            for norm_unit in (1, p-1):
                                y = beta[d]//den * pow(norm_unit, -h, p) % p
                                factor = pow(unit**f * pow(norm_unit, -1, p), h, p)
                                assert y == factor*pow(v[d], f, p) % p
                                mistakes += int(y != pow(v[d], f, p))
                                num += 1
                    # The Laurent product argument uses exactly one exposed selection.
                    for f in (2, 3, 4):
                        for sel in combinations_with_replacement(range(n+1), f):
                            if sum(sel) % f or sel[0] == sel[-1]:
                                continue
                            d = sum(sel)//f
                            assert sum(H[j] for j in sel) > f*H[d]
                            higher += 1
        # Equal jumps, roots 1 and -1. Trace zero hides a Newton contact.
        b = companion([1, 0, -1])
        assert elementary(b)[1] == 0 and elementary(power(b, 2))[1] % p == 2
        collisions += 1
    assert mistakes
    print("Uniformizer-sensitive comparisons", num, "missing-unit failures", mistakes)
    print("Strict support inequalities", higher, "repeated-weight counterexamples", collisions)


def projector_test():
    p = 5
    modulus = p**2
    count = 0
    def mm(a, b):
        return [[x % modulus for x in r] for r in multiply(a, b)]
    def scaled(a, c):
        return [[x*c % modulus for x in r] for r in a]
    def eye(n):
        return [[int(i == j) for j in range(n)] for i in range(n)]
    def shift(a, c):
        return [[(x-c*int(i == j)) % modulus for j, x in enumerate(r)]
                for i, r in enumerate(a)]
    s = [[1, 1, 0], [0, 1, 1], [1, 0, 1]]
    inv = scaled([[1, -1, 1], [1, 1, -1], [-1, 1, 1]], pow(2, -1, modulus))
    assert mm(s, inv) == eye(3)
    for a in permutations(range(1, p), 3):
        for t in product(range(p), repeat=3):
            z = [x+p*y for x, y in zip(a, t)]
            diag = [[z[i]*int(i == j) for j in range(3)] for i in range(3)]
            m = mm(mm(s, diag), inv)
            for i in range(3):
                projector = eye(3)
                for j in range(3):
                    if j != i:
                        factor = scaled(shift(m, z[j]), pow(z[i]-z[j], -1, modulus))
                        projector = mm(projector, factor)
                want = [[s[k][i]*inv[i][l] % modulus for l in range(3)] for k in range(3)]
                assert projector == want
                count += 1
    print("Ordered projectors modulo 25", count)


if __name__ == "__main__":
    block_tests()
    contact_tests()
    restriction_tests()
    projector_test()
