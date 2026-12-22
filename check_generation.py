"""Independent exact controls for the Weyl and interpolation arguments.

No external packages. Coordinates on the two rank-two tori are additive.
The G2 Weyl group is generated here by permutations and inversion, with
no use of the reflection numbering in the formalization.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, product
from math import gcd, factorial


def verify(b, what):
    if not b:
        raise ArithmeticError(what)


def rank(rows):
    rows = [list(map(Q, r)) for r in rows]
    if not rows:
        return 0
    j = 0
    for i in range(len(rows[0])):
        u = next((k for k in range(j, len(rows)) if rows[k][i]), None)
        if u is None:
            continue
        rows[j], rows[u] = rows[u], rows[j]
        c = rows[j][i]
        rows[j] = [x / c for x in rows[j]]
        for k in range(j + 1, len(rows)):
            rows[k] = [x - rows[k][i] * y for x, y in zip(rows[k], rows[j])]
        j += 1
    return j


def groups():
    weights = [(1, 0), (0, 1), (-1, -1)]
    g2 = {tuple(s * t for a in p[:2] for t in a)
          for p in permutations(weights) for s in (1, -1)}
    # The cover SL2 x SL2 has coordinates u,v. On the quotient use
    # u+v,u-v, so the two Weyl signs become signed exchanges.
    so = {tuple(s * t for a in p for t in a)
          for p in permutations(weights[:2]) for s in (1, -1)}
    verify(len(g2) == 12 and len(so) == 4, 'Weyl orders')
    return [('G2', g2), ('SO4', so)]


def compose(p, q):
    a, b, c, d = p
    e, f, g, h = q
    return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h


def torus_subgroups(n):
    # Hermite form for the preimage in Z^2 containing n Z^2.
    div = [a for a in range(1, n + 1) if n % a == 0]
    for a, c in product(div, repeat=2):
        for b in range(c):
            if (n//a)*b % c == 0:
                yield frozenset(((i*a) % n, (i*b+j*c) % n)
                                for i in range(n//a) for j in range(n//c))


def fixed(n, w, p):
    x, y = p
    a, b, c, d = w
    return (a*x+b*y-x) % n == 0 and (c*x+d*y-y) % n == 0


def rows(m, degree):
    a, b, c, d = m
    if degree == 1:
        return (a, b), (c, d)
    return (a*a, 2*a*b, b*b), (a*c, a*d+b*c, b*d), (c*c, 2*c*d, d*d)


@lru_cache(None)
def reynolds(h, r):
    return tuple(tuple(map(sum, zip(*v))) for v in zip(*(rows(w, r) for w in h)))


@lru_cache(None)
def generated(hs):
    w = frozenset.intersection(*hs)
    if w in hs:
        return 'single'
    def degree_rank(r):
        return rank([v for h in hs for v in reynolds(h, r)])
    if degree_rank(1) == 2:
        verify(len(w) == 1, 'linear span')
        return 'two lines'
    verify(w == frozenset({(1,0,0,1), (-1,0,0,-1)}), ('stabilizer', w, hs))
    verify(degree_rank(2) == 3, 'quadratic span')
    return 'three quadrics'


def check_groups(limit):
    for label, w in groups():
        verify({compose(a, b) for a, b in product(w, repeat=2)} == w, 'group law')
        out = Counter()
        for n in range(1, limit + 1):
            table = {p: frozenset(t for t in w if fixed(n, t, p))
                     for p in product(range(n), repeat=2)}
            div = [x for x in range(1, n+1) if n % x == 0]
            expected = sum(gcd(x, y) for x, y in product(div, repeat=2))
            seen = set()
            for d in torus_subgroups(n):
                verify(d not in seen and (0,0) in d, 'subgroup duplicate')
                seen.add(d)
                hs = frozenset(table[p] for p in d)
                out[generated(hs)] += 1
            verify(len(seen) == expected, ('enumeration', n))
        print(label, 'all subgroups of T[n] for 1 <= n <=', limit,
              'total', sum(out.values()), sorted(out.items()))
        verify(out['two lines'] > 0, 'linear stress case missing')
        if label == 'G2':
            verify(out['three quadrics'] > 0, 'quadratic stress case missing')


def check_g2():
    short = [(1,0), (0,1), (-1,-1)]
    v = [(0,0)] + [(s*x,s*y) for x,y in short for s in (1,-1)]
    ad = v + [(0,0)] + [(x-u,y-t) for (x,y),(u,t) in permutations(short, 2)]
    ext = [(x+u,y+t) for i,(x,y) in enumerate(v) for u,t in v[i+1:]]
    verify(Counter(ext) == Counter(v+ad), 'exterior square')
    verify(Counter(y for x,y in v) == {0:3, 1:2, -1:2}, 'short kernel')
    verify(Counter(x+y for x,y in v) == {0:1, 1:2, -1:2, 2:1, -2:1}, 'long kernel')
    print('G2 exterior square and both connected root kernels passed')


def check_interpolation():
    # Simultaneous slots with different spectra. Reconstruct the
    # characteristic recurrence from power sums without using roots.
    sizes = [2, 3, 4, 7, 8, 14]
    total = 0
    for n in sizes:
        for slot in range(4):
            x = [((i+1)*(slot+1)) % 9 - 4 for i in range(n)]
            a = [(-1)**(i+slot) * (i+2) for i in range(n)]
            e = [1]
            for k in range(1, n+1):
                e.append(sum(Q((-1)**(j-1), k) * e[k-j] * sum(y**j for y in x)
                             for j in range(1, k+1)))
            tr = [sum(c*y**r for c,y in zip(a,x)) for r in range(n)]
            for r in range(n, 3*n+2):
                tr.append(sum((-1)**(j-1) * e[j] * tr[r-j] for j in range(1, n+1)))
                verify(tr[r] == sum(c*y**r for c,y in zip(a,x)), 'Cayley-Hamilton')
                total += 1
            vs = [[t**j for j in range(n+1)] for t in range(2, n+3)]
            verify(rank(vs) == n+1, 'Vandermonde')
            jet = [Q(tr[j],factorial(j)) for j in range(n+1)]
            for t, row in enumerate(vs,2):
                v = sum(c*sum(Q((t*y)**j,factorial(j)) for j in range(n+1))
                        for c,y in zip(a,x))
                verify(v == sum(b*z for b,z in zip(row,jet)), 'jet')
    print('interpolation and simultaneous power trace recurrence passed', total, 'terms')


def negative_controls():
    # Without the arithmetic slice, a cusp can agree on points.
    # In Q[t]/t^N, the unital span of t^2,t^3 and their products omits t.
    for n in range(2,18):
        visible = {2*a+3*b for a,b in product(range(n),repeat=2) if 2*a+3*b < n}
        verify(visible == set(range(n)) - {1}, 'cusp control')
    # Two of the T[2] quadratic directions do not suffice.
    verify(rank([(1,0,0),(0,0,1)]) == 2, 'dropped square')
    verify(rank([(1,0,0),(0,0,1),(1,2,1)]) == 3, 'restored square')
    # Linear cancellation can fail to imply equality at inverse points
    # if a doublet splits into two copies of the same character.
    verify(2*1 + 1*(-2) == 0 and 2*2 + Q(1,4) != 2*Q(1,2)+4, 'split doublet')
    print('negative controls passed for cusp, missing square, split doublet')


if __name__ == '__main__':
    check_groups(36)
    check_g2()
    check_interpolation()
    negative_controls()
