"""Exact controls for compact Hecke fibers and the test on the projective line.

The local models use a finite prime field or the rational numbers. All
polynomials are in ascending order of coefficients. No numerical tolerance.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations, product
from math import factorial, prod


def partitions(n, m=None):
    if n == 0:
        yield ()
    if m is None:
        m = n
    for d in range(min(n, m), 0, -1):
        for tail in partitions(n-d, d):
            yield (d, *tail)


def mul(a, b):
    z = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            z[i+j] += x*y
    return z


def poly(roots):
    p = [1]
    for a in roots:
        p = mul(p, [-a, 1])
    return p


def rank_mod(columns, p):
    pivots = {}
    for c in columns:
        v = [x % p for x in c]
        for i in range(len(v)):
            if not v[i]:
                continue
            if i not in pivots:
                pivots[i] = [a*pow(v[i], -1, p) % p for a in v]
                break
            v = [(x-v[i]*y) % p for x, y in zip(v, pivots[i])]
    return len(pivots)


def tangent():
    # Each block receives two private nonzero roots, with arbitrary
    # multiplicities. Compare two constructions of the tangent over Z.
    count = repeated = 0
    p = 101
    for n in range(1, 10):
        for sizes in partitions(n):
            picks = [tuple(combinations_with_replacement((2*i+1, 2*i+2), d))
                     for i, d in enumerate(sizes)]
            for blocks in product(*picks):
                allroots = sum(blocks, ())
                cols = []
                for a, b in enumerate(blocks):
                    off = sum(blocks[:a]+blocks[a+1:], ())
                    d = [(len(b)-j)*x for j, x in enumerate(poly(b))]
                    c = mul(poly(off), d)
                    # Compare with a separate derivative by the product rule.
                    exp = [0] * (n+1)
                    for j, y in enumerate(b):
                        coeff = poly(off+b[:j]+b[j+1:])
                        for k, x in enumerate(coeff):
                            exp[k] -= y*x
                    assert c == exp
                    cols.append(c)
                assert rank_mod(cols, p) == len(sizes)
                assert len(allroots) == n
                repeated += len(set(allroots)) < n
                count += 1
    # Collision of two different blocks of size one.
    c = mul([-1, 0], [-1, 1])
    assert rank_mod([c, c], p) == 1
    return count, repeated


def chamber():
    # For genus zero and the trivial base label the normalized crossing is
    # (q-x)/(1-qx).  Use rational generic centers 5^j and q=4.  A full
    # reversal clears all adjacent poles. Count all orders doing this.
    q = 4
    total = optimal = examples = 0
    for n in range(1, 8):
        for sizes in partitions(n):
            u = [Q(5)**j * Q(2)**(d-1-2*k)
                 for j, d in enumerate(sizes) for k in range(d)]
            wall = []
            other = []
            for i in range(n):
                for j in range(i+1, n):
                    x = u[j]/u[i]
                    if q*x == 1:
                        wall.append((i, j, q-x))
                    else:
                        h = (q-x)/(1-q*x)
                        assert h * ((q-1/x)/(1-q/x)) == 1
                        other.append((i, j, h))
            assert len(wall) == n - len(sizes)
            success = 0
            for pos in permutations(range(n)):
                # pos[a] records the final position of source a.
                total += 1
                if any(pos[i] < pos[j] for i, j, _ in wall):
                    continue
                value = prod(r for i, j, r in wall)
                value *= prod(r for i, j, r in other if pos[i] > pos[j])
                assert value
                success += 1
            assert success * prod(factorial(d) for d in sizes) == factorial(n)
            examples += 1
            optimal += success
    return examples, total, optimal

def adjacency(q, v):
    out = [(q+1)*(v[1] if len(v) > 1 else 0)]
    for i in range(1, len(v)+1):
        out.append(q*v[i-1]+(v[i+1] if i+1 < len(v) else 0))
    return out


def projection(q, v, sign):
    # Inverse cardinalities of projective automorphism groups.
    return Q(v[0], q*(q*q-1)) + sum(Q(sign**i * x, (q-1)*q**(i+1))
                                      for i, x in enumerate(v) if i)


def projective():
    # In support degrees 0..N the two residual functionals are independent.
    # T^j (T^2-(q+1)^2) b_0 with j=0,..,N-2 should span the joint kernel.
    checks = 0
    for q in [2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31]:
        generator = adjacency(q, adjacency(q, [1]))
        generator[0] -= (q+1)**2
        assert generator == [-(q+1), 0, q*q]
        columns = []
        v = generator
        for n in range(2, 33):
            assert v[-1] == q**n
            columns.append(v + [0]*(33-len(v)))
            assert rank_mod(columns, 101) == n-1
            for sign in (1, -1):
                assert projection(q, v, sign) == 0
                # Check the eigenvalue of the functional on a point mass.
                b = [0]*n + [1]
                assert projection(q, adjacency(q, b), sign) == (
                    sign * (q+1) * projection(q, b, sign))
            v = adjacency(q, v)
            checks += 1
    return checks


def sign_descent():
    # A sign change of the square root acts on a rank n Satake tuple by
    # (-1)^(n-1). Compare term by term after reassembling the strings.
    checks = 0
    for n in range(1, 35):
        for r in range(1, n+1):
            for d in range(1, n//r + 1):
                twist = n-r+d-1
                for j in range(d):
                    e = twist + (r-1) + (d-1-2*j)
                    assert (e - (n-1)) % 2 == 0
                    for k in range(1, n+1):
                        assert (k*e - k*(n-k)) % 2 == 0
                        checks += 1
    return checks


def determinant():
    # Include disconnected determinant tori. On every translated component
    # test an explicit cocharacter moving each relative ratio.
    from math import gcd
    count = pairs = disconnected = 0
    for n in range(1, 21):
        for masses in partitions(n):
            g = gcd(*masses)
            count += g
            if g > 1:
                disconnected += g
            for i, a in enumerate(masses):
                for j in range(i+1, len(masses)):
                    b = masses[j]
                    step = [0] * len(masses)
                    step[i] = b
                    step[j] = -a
                    assert sum((v//g)*k for v, k in zip(masses, step)) == 0
                    assert step[i]-step[j] > 0
                    pairs += g
    return count, disconnected, pairs


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions required")
    print("Tangent inputs, including repeated roots", *tangent())
    print("String patterns, chamber orders, attaining all poles", *chamber())
    print("Projective rank two support bounds with exact mass tests", projective())
    print("Satake sign and exterior power identities", sign_descent())
    print("Determinant components, components in disconnected families, moving ratios",
          *determinant())
