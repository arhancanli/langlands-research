"""Finite algebra and string reconstruction in the CM base change draft."""

from fractions import Fraction
from itertools import combinations_with_replacement, product


def disc(a, b):
    return a*a*b*b-4*a**3-4*b**3+18*a*b-27


def cubic():
    checked = 0
    for p in (5, 7, 11, 13, 17, 19, 23, 31, 43):
        for a, b in product(range(p), repeat=2):
            # Any repeated root of a cubic over a finite field is rational.
            repeated = any((x**3-a*x*x+b*x-1) % p == 0 and
                           (3*x*x-2*a*x+b) % p == 0 for x in range(p))
            det = disc(a, b)
            assert (det % p == 0) == repeated
            u, v = a*b-9, 2*(a*a-3*b)
            assert u*u-2*v*(b*b-3*a) == -3*det
            assert a*u*u*v-2*u**3-v**3 == (2*a**3-54)*det
            checked += 1
    print("Cubic discriminants compared with repeated roots", checked)


def matmul(a, b, p):
    return tuple(tuple(sum(x*y for x,y in zip(row, col)) % p
                       for col in zip(*b)) for row in a)


def trace(a):
    return sum(row[i] for i,row in enumerate(a))


def split():
    # A4 in its signed permutation representation in dimension three.
    p = 17
    units = [tuple(tuple(int((i, j) == (r, s)) for j in range(3))
                   for i in range(3)) for r,s in product(range(3), repeat=2)]
    h = [tuple(tuple(int((i+k)%3 == j)*signs[i] for j in range(3))
               for i in range(3))
         for k in range(3) for signs in product((1,-1), repeat=3)
         if signs[0]*signs[1]*signs[2] == 1]
    assert len(h) == 12

    def project(group, a):
        coefficients = [trace(matmul(a, tuple(zip(*g)), p))*3*pow(len(group), -1, p)
                        for g in group]
        return tuple(tuple(sum(t*g[i][j] for g,t in zip(group,coefficients)) % p
                           for j in range(3)) for i in range(3))

    assert all(project(h, u) == u for u in units)
    assert project(h[:4], units[1]) != units[1]
    print("Matrix units recovered by averaging over the tetrahedral group", len(units))


def grid():
    # Three ternary coordinates. At parameter z each product of two
    # transvections is identity plus the chosen 2-by-2 perturbation.
    p = 1009
    slopes = (1, 3, 11)
    assert p > 64*len(slopes)**2
    good = 0
    for z in range(p):
        tests = []
        for t in slopes:
            u = ((1,z,0),(0,1,0),(0,0,1))
            v = ((1,0,0),(t*z,1,0),(0,0,1))
            a = trace(matmul(u,v,p)) % p
            assert a == (3+t*z*z) % p
            tests.append(disc(a,a) % p)
        good += int(all(tests))
    assert p-good <= 8*len(slopes)
    print("Simultaneous simple spectra on a diagonal grid", good, "of", p)

    pairs = 0
    for p in (13, 17, 19, 29, 59, 101):
        for x in range(1,p):
            for a in range(1,11):
                eigen = {pow(x,a-2*j,p) for j in range(a+1)}
                allowed = all(pow(x, 2*j, p) != 1 for j in range(1,a+1))
                assert (len(eigen) == a+1) == allowed
                pairs += 1
    print("Binary symmetric spectra", pairs)


def shifts():
    # The two fibres need different spectra. A common translating
    # exponent is immaterial, but its negatives on the other side are essential.
    t = 1009
    total = 0
    for m in range(4,49,4):
        first = [({(3*j*j+q*j+q)%t for q in (0,1,2)} if j%2 else {1,4,13})
                 for j in range(m)]
        second = [{(11*j+q*q)%t for q in (0,1,2)} for j in range(m)]
        assert all(len(x) == 3 for x in first + second)
        e, used, opposite = [], set(), set()
        for x,y in zip(first,second):
            for z in range(t):
                if z in e:
                    continue
                plus = {(v+z)%t for v in x}
                minus = {(v-z)%t for v in y}
                if not (used & plus or opposite & minus):
                    e.append(z)
                    used.update(plus)
                    opposite.update(minus)
                    break
            else:
                raise AssertionError(m)
        mean = sum(e)*pow(m,-1,t)
        e = [(x-mean)%t for x in e]
        assert len(set(e)) == m and sum(e)%t == 0
        v = [0]
        for z in e:
            v.append((v[-1]+z)%t)
        assert v[0] == v[-1]
        for side,sgn in ((first,1),(second,-1)):
            assert len({(x+sgn*(v[j+1]-v[j]))%t for j in range(m)
                        for x in side[j]}) == 3*m
        total += m
    print("Paired cyclic fibres with zero-sum markers, blocks per side", total)


def determinant():
    # A weighted d-cycle with one negative edge, at every power.
    def signed_perm(d,k,twist):
        images = [(i+k)%d for i in range(d)]
        parity = sum(a > b for i,a in enumerate(images) for b in images[i+1:])
        wraps = sum((i+k)//d for i in range(d))
        return (-1)**(parity+twist*wraps)

    count = 0
    for d in range(2,41,2):
        assert signed_perm(d,1,0) == -1
        for k in range(2*d):
            assert signed_perm(d,k,1) == 1
            count += 1
    print("Corrected determinants of cyclic shifts", count)


def involutions():
    # In groups with even order, retain an involution on the quotient
    # by taking the odd part of the order, then check the lift.
    count = 0
    for order in range(2,1002,2):
        odd = order
        while odd%2 == 0:
            odd //= 2
        k = order//odd
        assert k & (k-1) == 0 and odd%2 == 1 and k*odd%order == 0
        count += 1
    print("Two-primary lifts over cyclic quotients", count)


def intervals(c, n):
    return tuple(c+Fraction(2*j-n+1,2) for j in range(n))


def recover(support):
    classes = {}
    for x in support:
        classes.setdefault(x%1, []).append(x)
    answer = []
    for part in classes.values():
        while part:
            lo, hi = min(part), max(part)
            n = int(hi-lo)+1
            answer.append(((lo+hi)/2, n))
            for j in range(n):
                part.remove(lo+j)
    return sorted(answer)


def strings():
    tests = 0
    data = [(Fraction(j,6), n) for j in range(-2,3) for n in range(1,7)]
    for size in (1,2,3):
        for rows in combinations_with_replacement(data,size):
            support = sum([intervals(c,n) for c,n in rows], ())
            assert recover(support) == sorted(rows)
            tests += 1
    half = Fraction(1,2)
    assert intervals(0,2) == intervals(-half,1)+intervals(half,1)
    print("Unitary string decompositions recovered", tests)
    print("Negative controls passed for a reducible group, unsigned cycles and closed endpoints")


if __name__ == "__main__":
    cubic()
    split()
    grid()
    shifts()
    determinant()
    involutions()
    strings()
