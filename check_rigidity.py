"""Independent, exact finite checks of the formulas in rigidity.tex.

This file uses the Python standard library. No Galois representation is
inferred from samples of primes. All finite test spaces are specified here.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def arrows(a,b):
    for length in range(1+min(a,b)):
        for src in combinations(range(a), length):
            for dst in permutations(range(b), length):
                yield tuple(zip(src,dst))


def divisors():
    # Point i represents q^i, so T sends i to i-1. An edge goes i -> i+1.
    fibers = {}
    total = 0
    max_choices = 0
    for mult in product(range(3), repeat=5):
        raw = Counter(dict(enumerate(mult)))
        expected = raw.copy()
        expected.subtract({i-1:m for i,m in enumerate(mult)})
        options = [list(arrows(a,b)) for a,b in zip(mult,mult[1:])]
        choices = 0
        for edges in product(*options):
            ker = {(i,j) for i,m in enumerate(mult) for j in range(m)}
            cok = set(ker)
            for i,layer in enumerate(edges):
                for x,y in layer:
                    ker.remove((i,x))
                    cok.remove((i+1,y))
            actual = Counter(i for i,j in ker)
            actual.subtract(i-1 for i,j in cok)
            key = tuple(actual[i] for i in range(-1,5))
            check(key == tuple(expected[i] for i in range(-1,5)), "edge deletion")
            check(fibers.setdefault(key,mult)==mult, "finite divisor injection")
            choices += 1
            total += 1
        max_choices = max(max_choices, choices)
    print(f"Monodromy  {total} arrow systems, {len(fibers)} divisors,"
          f" up to {max_choices} systems for one divisor")


def difference(a):
    return tuple(sorted(x-y for x,y in product(a,repeat=2)))


def arch():
    a = (0,1,4,10,12,17)
    b = (0,1,8,11,13,17)
    check(difference(a)==difference(b), "same differences")
    check(a!=b and a!=tuple(17-u for u in b[::-1]), "different profiles")
    total = ok = 0
    shapes = {}
    # Real parts in quarters with fixed common imaginary part removed.
    # p = r/4 + m/2, q = r/4 - m/2. Hermitian dual switches r to -r.
    pairs = [(r+2*m,r-2*m) for r in (-1,0,1) for m in range(-5,6)]
    for n in range(1,6):
        for P in combinations_with_replacement(pairs,n):
            if sorted(P)!=sorted((-q,-p) for p,q in P):
                continue
            x,y = zip(*P)
            total += 1
            roots = tuple(sorted(difference(x)+difference(y)))
            reg = len(set(x))==n and len(set(y))==n
            integral = all(z % 4 == 0 for z in roots)
            check((reg,integral)==shapes.setdefault(roots,(reg,integral)), "transfer")
            check(reg==(roots.count(0)==2*n), "zero count")
            if not integral:
                continue
            check(x[0]%2==0, "half integrality")
            e = (x[0]//2)%2
            check(all((p+2*e)%4==0 and (q-2*e)%4==0 for p,q in P), "angle")
            ok += 1
    print(f"Infinity  {total} Hermitian profiles, {len(shapes)} polynomials,"
          f" {ok} integral adjustments")
    print("Two inequivalent six-term regular lists share the signed differences")


def torsion():
    total = failed_without_divisibility = 0
    for ell in (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73):
        d = ell-1
        for n in range(1,17):
            for m in range(-2*d,2*d+1):
                solvable = any((n*x-m)%d==0 for x in range(d))
                check(solvable==(m%gcd(n,d)==0), "torsion equation")
                if d%n==0:
                    check(solvable==(m%n==0), "split prime")
                    total += 1
                elif solvable and m%n:
                    failed_without_divisibility += 1
    check(failed_without_divisibility>0, "necessity")
    print(f"Torsion  {total} split exponent tests,"
          f" {failed_without_divisibility} failures of the implication without n dividing ell-1")


def subnormal():
    # The standard character of S4 and its sign twist. On every proper
    # subnormal subgroup the two are the same since such a subgroup lies in A4.
    vals = []
    for p in permutations(range(4)):
        t = sum(i==j for i,j in enumerate(p))-1
        sign = (-1)**sum(p[i]>p[j] for i,j in combinations(range(4),2))
        vals.append((sign,(1+t)**2,(1+sign*t)**2))
    check(all(x==y for e,x,y in vals if e==1), "even restriction")
    check(any(x!=y for e,x,y in vals), "different endomorphism modules")
    for j in (0,1):
        check(sum(e**j*(x-y) for e,x,y in vals)==0, "linear character tests")
    print("S4  equal linear-character multiplicities and equal restrictions to A4,"
          " distinct full endomorphism characters")


def transpose(a):
    return list(zip(*a))


def product_matrix(a,b):
    bt = transpose(b)
    return [[sum(x*y for x,y in zip(row,col)) for col in bt] for row in a]


def difference_matrix(a,b):
    return [[x-y for x,y in zip(v,w)] for v,w in zip(a,b)]


def unit(n,i,j):
    return [[int(i==r and j==s) for s in range(n)] for r in range(n)]


def identity(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]


def flat(a):
    return tuple(x for v in a for x in v)


def act(a,b,v):
    d = len(a)
    m = [v[i*d:i*d+d] for i in range(d)]
    return flat(product_matrix(product_matrix(a,m),b))


def rank(rows):
    pivots = {}
    for row in rows:
        v = {j:Fraction(x) for j,x in enumerate(row) if x}
        while v:
            k = min(v)
            mult = v[k]
            if k not in pivots:
                pivots[k] = {j:x/mult for j,x in v.items()}
                break
            for j,x in pivots[k].items():
                v[j] = v.get(j,0)-mult*x
                if not v[j]:
                    del v[j]
    return len(pivots)


def tangent(n,gens):
    # All matrices here have integral entries. Rank is over the rationals.
    d = n*n
    basis = [unit(n,i,j) for i,j in product(range(n),repeat=2)]
    B = [unit(d,i,j) for i,j in product(range(d),repeat=2)]
    inner = [flat(transpose([flat(difference_matrix(product_matrix(a,b),
                                                   product_matrix(b,a)))
                             for b in basis])) for a in basis]
    check(rank(inner)==d-1, "inner dimension")
    changes = []
    for g,h in gens:
        check(product_matrix(g,h)==identity(n), "inverse")
        actions = []
        for a,b in ((g,h),(h,g)):
            actions.append(transpose([act(a,b,flat(e)) for e in basis]))
        changes.append(actions)

    # Transport multiplication by X at first order, evaluated on every
    # ordered pair of matrix units. Its kernel is the derivation space.
    def derivative(coords):
        images = [coords[j::d] for j in range(d)]
        r = []
        for a,b in product(range(d), repeat=2):
            u,i = divmod(a,n)
            j,v = divmod(b,n)
            # X(E_ui) E_jv + E_ui X(E_jv) - X(E_ui E_jv)
            for k,l in product(range(n),repeat=2):
                r.append((images[a][k*n+j] if l==v else 0)
                         + (images[b][i*n+l] if k==u else 0)
                         - (images[u*n+v][k*n+l] if i==j else 0))
        return tuple(r)

    # Codomain coordinates of the conjugation defects and their derivatives.
    raw = []
    differential = []
    for x in B:
        c = flat(x)
        deltas = [tuple(y-z for y,z in zip(act(g,h,c),c)) for g,h in changes]
        raw.append(tuple(v for row in deltas for v in row))
        differential.append(tuple(v for row in deltas for v in derivative(row)))
    r = rank(raw)
    r_inner = rank(tuple(v for g,h in changes for v in
                       (a-b for a,b in zip(act(g,h,op),op))) for op in inner)
    r_diff = rank(differential)
    check(d*d-r_diff == d*d-r+r_inner, "orbit vs tangent")
    print(f"Matrix algebra {n} by {n}  {len(gens)} generators,"
          f" centralizer {d*d-r}, extra inner directions {r_inner},"
          f" tangent dimension {d*d-r_diff}")


def tangent_cases():
    for n in (2,3):
        shear = identity(n)
        inv = identity(n)
        shear[0][1] = 1
        inv[0][1] = -1
        shift = identity(n)[1:]+identity(n)[:1]
        reflect = identity(n)
        reflect[0][0] = -1
        for gens in ([(shear,inv)], [(shift,transpose(shift)),(reflect,reflect)],
                     [(shear,inv),(shift,transpose(shift))]):
            tangent(n,gens)


if __name__ == "__main__":
    divisors()
    arch()
    torsion()
    subnormal()
    tangent_cases()
