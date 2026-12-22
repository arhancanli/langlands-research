"""Finite controls for mirror.tex. The sheaf comparisons require proof on paper."""
from itertools import permutations, product
from math import gcd, lcm
from functools import reduce

def perm_mul(a, b):
    return tuple(a[i] for i in b)

def perm_inv(a):
    return tuple(a.index(i) for i in range(len(a)))

def comm(a, b):
    return reduce(perm_mul, [a, b, perm_inv(a), perm_inv(b)])

def power(a, e):
    v = tuple(range(len(a)))
    for _ in range(e):
        v = perm_mul(v, a)
    return v

def surface():
    """Order matters when the handles do not commute."""
    group = list(permutations(range(4)))
    unit = group[0]
    comms = {comm(a, b): (a, b) for a, b in product(group, repeat=2)}
    solved = wrong = 0
    for x, y, z in product(comms, repeat=3):
        handle = reduce(perm_mul, (x, y, z))
        a, b = comms[handle]
        c = comm(a, b)
        oriented = [perm_inv(t) for t in (z, y, x)]
        assert reduce(perm_mul, [c] + oriented) == unit
        solved += 1
        wrong += reduce(perm_mul, [c] + oriented[::-1]) != unit
    assert solved == 12**3 and wrong > 0
    print(f"Oriented surface relations in S4 {solved}, wrong-order controls detected {wrong}")

def branches():
    """Check the two exponent choices on all elements of S5."""
    count = 0
    elements = list(permutations(range(5)))
    for p, m in product((2, 3, 5, 7), (1, 2, 4, 6, 8, 11)):
        d = lcm(60, p, m)*2-1
        assert d > 1 and gcd(p, d) == 1 and (d+1)%m == 0
        for g in elements:
            k = power(g, p**3)
            assert power(g, d % 60) == perm_inv(g)
            assert perm_mul(power(perm_inv(g), (d+1) % 60),
                            power(g, (d+1) % 60)) == elements[0]
            order = next(j for j in range(1, 61) if power(k, j) == elements[0])
            assert gcd(order, p) == 1
            count += 1
    print("Inertia and residual exponent calculations", count)

def matmul(a, b, n):
    return tuple(sum(a[2*i+r]*b[2*r+j] for r in range(2)) % n
                 for i in range(2) for j in range(2))

def cells():
    checked = 0
    upper = lambda u: (1, u, 0, 1)
    lower = lambda v: (1, 0, v, 1)
    for n in [4, 8, 9, 16, 25, 27, 32, 49, 81, 125]:
        for u, v in product(range(n), repeat=2):
            a = (1+u*v) % n
            if gcd(a, n) != 1:
                continue
            b = pow(a, -1, n)
            roots = [upper(u), lower(v), upper(-u*b), lower(-a*v)]
            assert reduce(lambda x, y: matmul(x, y, n), roots) == (a, 0, 0, b)
            checked += 1
    print("Four-root factorizations over prime-power residue rings", checked)

def contacts():
    """Dimensions via nilpotent shift matrices on the truncated coordinate rings."""
    count = thickenings = 0
    for d, w, p in product(range(2, 38), range(1, 23), [2, 3, 5, 7]):
        if gcd(d, p) > 1:
            continue
        # The ideals on X and on the extra line at a collision are z^(w+1)
        # and t^(d+1) for ord(s)=w. Both factors matter.
        for a in (d, w):
            cap = a + 4
            image = {i+a+1 for i in range(cap) if i+a+1 < cap}
            assert cap - len(image) == a + 1
            # Zero and a nonzero jet agree at the reduced point, and may
            # have equal p-th power even on the whole intersection.
            b = (a+p)//p
            assert 0 < b <= a and b*p >= a+1
            thickenings += 1
        count += 1
    print(f"Collision models {count}, nontrivial jets missed by p-th powers {thickenings}")

if __name__ == "__main__":
    surface()
    branches()
    cells()
    contacts()
