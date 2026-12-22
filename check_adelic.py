"""Finite models of the commutator and tensor-root arguments, using exact arithmetic."""
from fractions import Fraction
from itertools import product

ID = (1, 0, 0, 1)


def matrices(p):
    return {m for m in product(range(p), repeat=4) if (m[0]*m[3]-m[1]*m[2]) % p == 1}


def mul(p, x, y):
    a, b, c, d = x
    u, v, w, z = y
    return ((a*u+b*w) % p, (a*v+b*z) % p, (c*u+d*w) % p, (c*v+d*z) % p)


def inv(p, x):
    a, b, c, d = x
    return d, -b % p, -c % p, a


def comm(p, x, y):
    return mul(p, mul(p, x, y), inv(p, mul(p, y, x)))


def generated(p, xs):
    seen, frontier = {ID}, [ID]
    while frontier:
        x = frontier.pop()
        for y in xs:
            z = mul(p, x, y)
            if z not in seen:
                seen.add(z)
                frontier.append(z)
    return seen


def table(p):
    group = matrices(p)
    assert len(group) == p*(p*p-1)
    # The Borel subgroup shows that linear growth in the index can fail.
    stabilizer = {x for x in group if x[2] == 0}
    assert len(stabilizer) * (p+1) == len(group)
    assert (1, 0, 1, 1) not in stabilizer
    print(f"PASS proper stabilizer index {p+1} at prime {p}")
    # An upper and a lower unipotent generate. Both have order exactly p.
    generators = [(1, 1, 0, 1), (1, 0, 1, 1)]
    for s in generators:
        x = ID
        for i in range(p):
            x = mul(p, x, s)
            assert (x == ID) == (i+1 == p)
    assert generated(p, generators) == group
    single = {comm(p, a, b): (a, b) for a in group for b in group}
    pair = {mul(p, x, y): single[x]+single[y] for x in single for y in single}
    if p == 3:
        assert len(pair) == 8 and generated(p, single) == set(pair)
        print("PASS small-prime exception at 3 gives 8 out of 24")
        return None
    assert pair.keys() == group
    neg = lambda g: tuple(-z % p for z in g)
    for t, (a, b, c, d) in pair.items():
        assert mul(p, comm(p, neg(a), b), comm(p, c, neg(d))) == t
    print(f"PASS SL(2,{p}) has {len(group)} elements reached by two commutators")
    return pair


def simultaneous():
    # The third coordinate is held fixed even while central signs change.
    a, b = table(5), table(7)
    primes = (5, 7, 3)
    signs = (ID, (2, 0, 0, 2), ID, (2, 0, 0, 2))
    count = 0
    for x, y in product(a, b):
        images = []
        for p, (s, t, u, v) in zip(primes, (a[x], b[y], signs)):
            images.append(mul(p, comm(p, s, t), comm(p, u, v)))
        assert images == [x, y, ID]
        count += 1
    assert count == 40320
    print(f"PASS {count} simultaneous prescriptions with identity at 3")


def tensor():
    # Central correlation in two products, using all pairs in SL(2,5).
    group = matrices(5)
    kron = lambda a, b: tuple(x*y % 5 for x in a for y in b)
    assert len({kron(a, a) for a in group}) == 60
    assert len({kron(a, b) for a in group for b in group}) == 7200
    assert len({(kron(a, a), kron(b, b)) for a in group for b in group}) == 3600
    assert len({(a, a) for a in group}) == len(group)
    print("PASS tensor kernels of sizes 2 and 4, duplicated labels constrained diagonally")

    # The Klein four group is disconnected. Character squares can coincide
    # with no character twist identifying the representations.
    def traces(m):
        return tuple(sum(n*(-1)**bin(i & j).count("1") for i, n in enumerate(m))
                     for j in range(4))
    x, y = (3, 1, 1, 1), (2, 2, 2, 0)
    assert traces(x) == (6, 2, 2, 2) and traces(y) == (6, 2, 2, -2)
    assert tuple(t*t for t in traces(x)) == tuple(t*t for t in traces(y))
    assert all(tuple(x[i ^ j] for i in range(4)) != y for j in range(4))
    print("PASS equal character squares on four components need not have conjugate roots")


def normalizer():
    # Diagonal rational matrices on the rank-two matrix units, at 5.
    integral = lambda x: x.denominator % 5 != 0
    for a, b in product(range(-8, 9), repeat=2):
        x = [Fraction(5)**a, Fraction(5)**b]
        preserves = all(integral(u/v) for u in x for v in x)
        assert preserves == (a == b)
        if a+b == 0:
            assert preserves == all(integral(u) for u in x)
        if a == b < 0:
            assert preserves and not any(integral(u) for u in x)
    print("PASS 289 matrix-unit tests, including nonintegral scalar normalizers")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimization to retain assertions")
    table(3)
    simultaneous()
    tensor()
    normalizer()
