"""Finite algebra and trace checks for the critical orbit argument."""
from itertools import product
from math import gcd
from pathlib import Path
from runpy import run_path

SOURCE = run_path(str(Path(__file__).with_name('check_excess.py')))


def check(expr, *data):
    if not expr:
        raise ArithmeticError(data)


def normal():
    # M over small rings, including nonfields. Test a basis and
    # perturbed vectors for the affine action (c-h) M^{-1}.
    count = 0
    for n in (2, 3, 4, 5, 8, 9):
        vectors = [(0, 0), (1, 0), (0, 1), (2, 3), (-1, 7)]
        for a, b, c, d in product(range(n), repeat=4):
            det = a*d-b*c
            if gcd(det, n) != 1:
                continue
            e = pow(det, -1, n)
            for (x, y), (s, t), (u, v) in product(vectors, repeat=3):
                i = e*((x-s)*d-(y-t)*c)
                j = e*((y-t)*a-(x-s)*b)
                check((i*a+j*c+s-x) % n == (i*b+j*d+t-y) % n == 0)
                check((s*u+t*v+i*(a*u+b*v)+j*(c*u+d*v)-x*u-y*v) % n == 0)
                count += 1
    print("Affine changes over six residue rings", count)


def weights():
    for name, p in [('C3', 2), ('D4', 2), ('G2', 2), ('F4', 3),
                    ('E6', 3), ('E8', 5)]:
        levels, matrices = SOURCE['matrices'](name)
        defects = [len(B)-SOURCE['rk'](B, p) for B in matrices]
        check(sum(defects) == 1 and defects[p-1] == 1, name)
        for g in range(2, 27):
            w = lambda i: g if i == 1 else (2*i-1)*(g-1)
            orbit = sum(w(i)*h for i, h in enumerate(levels, 1))
            tangent = w(1)*levels[0] + sum(w(i)*SOURCE['rk'](B, p)
                                           for i, B in enumerate(matrices, 2))
            check(orbit-tangent == w(p+1), name, p, g)
            for z in (0, 1, 5):
                full = w(1)*(z+levels[0]) + sum(w(i+1)*h for i, h in enumerate(levels, 1))
                dim = levels[0]+2*sum(levels)+z
                check(full-orbit == dim*(g-1)+z)
            if g == 2:
                print(name, "at", p, "genus 2 orbit", orbit,
                      "tangent rank", tangent, "lost", orbit-tangent)


def corners():
    # For each regular sector with both first coordinates positive,
    # test the obstruction to adjoining a ramified constant at it.
    count = 0
    sectors = [((1, 0), (0, 1))]
    for _ in range(13):
        new = []
        for l, r in sectors:
            d, c = l
            f, e = r
            check(d*e-c*f == 1 and gcd(d, f) == 1)
            check(not any(d % n == f % n == 0 for n in range(2, 80)))
            u, v = d+f, c+e
            # t^u / pi^v on the exceptional ray has pole left
            # and zero right, and is a unit generically.
            check(u*c-v*d == -1 and u*e-v*f == 1)
            new.extend(((l, (u, v)), ((u, v), r)))
            count += 1
        sectors = new
    print("Unimodular sectors and end orientations", count)


def traces():
    # r(u)=(p u,u^p) for each positive coordinate. At p its field
    # points distinguish u but all infinitesimal translations vanish.
    # Product with a node vw, weights 2 and -1, contributes q on
    # the strict attractor w=0. The punctured line, extended by
    # zero and tested with its coordinate, contributes -1.
    count = 0
    for p in (2, 3, 5, 7):
        def arc(x):
            return p*x % p, pow(x, p, p)
        for x, t in product(range(p), repeat=2):
            check(arc((x+t) % p) == tuple((a+b) % p for a, b in zip(arc(x), arc(t))))
            check((p*t % p, p*x**(p-1)*t % p) == (0, 0))
        for m in range(4):
            image = {tuple(arc(u) for u in w) for w in product(range(p), repeat=m)}
            check(len(image) == p**m)
            nodes = [sum(v*w % p == a for _ in image
                         for v in range(p) for w in range(p) if w == 0) for a in (0, 1)]
            open_line = [sum(x == a and x != 0 for _ in image
                             for x in range(p)) for a in (0, 1)]
            for n, k in product(range(6), repeat=2):
                t0, t1 = (n*nodes[j]+k*open_line[j] for j in (0, 1))
                check(t0-t1 == p**m*(n*p-k))
                if m and n*p != k:
                    check(t0-t1 != n*p-k)
                count += 1
    print("Orbit-weighted pairs of stalk sums", count)


def scalar():
    # The same comparison on a spanning set in every degree matters.
    # A field modulo which every trace cancels need not detect equality.
    count = 0
    for a, b, d in product(range(-5, 6), repeat=3):
        if not d:
            continue
        # F on a degree with three spanning arrows, including the
        # sum of the two basis arrows. Change coordinates by a shear.
        vectors = [(1, 0), (0, 1), (1, 1)]
        F = lambda x, y: (a*x+y, x+b*y)
        M = lambda x, y: (x+3*y, y)
        G = lambda x, y: (d*((a+3)*(x-3*y)+(1+3*b)*y), d*((x-3*y)+b*y))
        for z in vectors:
            check(G(*M(*z)) == tuple(d*t for t in M(*F(*z))))
        check(G(1, 0)[0]+G(0, 1)[1] == d*(a+b))
        count += 1
    check(2-1 != 0 and 1*2-2*1 == 0)  # independent degree scalars can cancel
    print("Spanning-arrow comparisons", count)


if __name__ == '__main__':
    normal()
    weights()
    corners()
    traces()
    scalar()
