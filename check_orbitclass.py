"""Finite checks for Solvable transfer with repeated weights. Standard library only."""
from collections import Counter
from itertools import product, combinations_with_replacement
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def sign(q):
    return 1 if q > 0 else -1


# 1, i, j, k are coded by 1, 2, 3, 4.
Q = (1, -1, 2, -2, 3, -3, 4, -4)
D = (1, -1, 2, -2)


def mul(x, y):
    a, b = abs(x), abs(y)
    if a == 1 or b == 1:
        return x * y
    if a == b:
        return -sign(x) * sign(y)
    return sign(x) * sign(y) * (9-a-b) * (1 if (b-a) % 3 == 1 else -1)


def inv(x):
    return x if abs(x) == 1 else -x


def rot(x, t):
    return x if abs(x) == 1 else sign(x) * (2 + (abs(x)-2+t) % 3)


def bmul(x, y):
    q, t = x
    r, u = y
    return mul(q, rot(r, t)), (t+u) % 3


def binv(x):
    q, t = x
    return rot(inv(q), -t), -t % 3


B = tuple(product(Q, range(3)))


def binary_trace(x):
    # The order-three element is -(1+i+j+k)/2.
    q, t = x
    if t == 0:
        return 2 * q if abs(q) == 1 else 0
    if abs(q) == 1:
        return -q
    return sign(q) * (1 if t == 1 else -1)


def action(q, v):
    x, y = v
    u, w = ((x, y), (2*x, 3*y), (y, -x), (2*y, -3*x))[abs(q)-1]
    return (sign(q)*u) % 5, (sign(q)*w) % 5


def plus(x, y):
    return (x[0]+y[0]) % 5, (x[1]+y[1]) % 5


V = tuple(product(range(5), repeat=2))
zero = (0, 0)


def gmul(x, y):
    b, v, q = x
    c, w, r = y
    return bmul(b, c), plus(v, action(q, w)), mul(q, r)


def ginv(x):
    b, v, q = x
    return binv(b), action(-inv(q), v), inv(q)


def diag(q):
    return (q, 0), zero, q


def binary_group():
    assert all(mul(x, inv(x)) == 1 for x in Q)
    for x, y, z in product(Q, repeat=3):
        assert mul(mul(x, y), z) == mul(x, mul(y, z))
        assert rot(mul(x, y), 1) == mul(rot(x, 1), rot(y, 1))
    for x, y, z in product(B, repeat=3):
        assert bmul(bmul(x, y), z) == bmul(x, bmul(y, z))
        assert bmul(x, binv(x)) == (1, 0)
        assert binary_trace(bmul(x, y)) == binary_trace(bmul(y, x))
    assert sum(binary_trace(x)**2 for x in B) == len(B)
    assert sum(binary_trace((q, 0))**2 for q in Q) == len(Q)
    # Commutators generate the quaternion kernel, hence no quotient of order two.
    comm = {bmul(bmul(x, y), bmul(binv(x), binv(y))) for x, y in product(B, repeat=2)}
    assert comm == {(q, 0) for q in Q}
    for q, r, v in product(Q, Q, V):
        assert action(mul(q, r), v) == action(q, action(r, v))
    assert {plus(action(-1, v), action(-1, v)) for v in V} == set(V)
    print("PASS binary tetrahedral group, derived subgroup of size 8, trace norms 1, plane action")


def induced(q):
    # Faithful line on <i>, with coset representatives 1 and j.
    character = {1: 1, -1: -1, 2: 1j, -2: -1j}
    values = (mul(inv(u), mul(q, u)) for u in (1, 3))
    return sum(character.get(x, 0) for x in values)


def q_table():
    linear = [{q: (1, a, b, a*b)[abs(q)-1] for q in Q}
              for a, b in product((1, -1), repeat=2)]
    two = {q: binary_trace((q, 0)) for q in Q}
    assert two == {q: induced(q) for q in Q}
    assert all(f[mul(q, r)] == f[q]*f[r] for f in linear for q, r in product(Q, Q))
    for f, g in product(linear+[two], repeat=2):
        assert sum(f[q]*g[q] for q in Q) == 8*(f == g)
    assert sum(f[1]**2 for f in linear+[two]) == len(Q)
    assert linear[0][1]+linear[1][1] == two[1]
    assert linear[0][2]+linear[1][2] != two[2]
    # Central cover of V_4. A projective line would have a symmetric multiplier.
    c = {(i, j): sign(mul(i, j)) for i, j in product(range(1, 5), repeat=2)}
    for i, j, k in product(range(1, 5), repeat=3):
        assert c[i, j]*c[abs(mul(i, j)), k] == c[j, k]*c[i, abs(mul(j, k))]
    assert c[2, 3] != c[3, 2]
    print("PASS four lines, one plane, singular impostor rejected, nonsplit multiplier detected")


def fibre():
    # A fixed incidence (g,rT) is uniquely r q r^-1, rT, for q in T.
    # Comparing the coefficient of every such coset tests all diagonal labels
    # in a wreath product, without enumerating the exponential-size kernel.
    G = set(product(B, V, Q))
    T = {diag(q) for q in Q}
    K = {g for g in G if g[2] in D}
    assert len(G) == 4800 and len(K)*2 == len(G)
    assert T & K == {diag(q) for q in D}
    reps = [(b, v, 1) for b, v in product(B, V)]
    assert len(reps) == 600 and {gmul(r, t) for r in reps for t in T} == G
    assert all(gmul(ginv(g), g) == diag(1) for g in G)
    fixed = Counter()
    for r, q in product(reps, Q):
        g = gmul(gmul(r, diag(q)), ginv(r))
        assert gmul(g, r) == gmul(r, diag(q))
        assert binary_trace(g[0]) == induced(q)
        fixed[g] += 1
    assert sum(fixed.values()) == len(G)
    assert fixed[diag(1)] == 600
    assert sum(binary_trace(g[0])**2 * n for g, n in fixed.items()) == len(G)
    assert len(G)//len(T) == len(K)//len(D) == 600 and len(G)//len(D) == 1200
    print("PASS 4800 fixed incidences, predicted ranks 600 and 1200")


def weights():
    strings = []
    for n in range(6):
        for m in range(-7, 8):
            a = Fraction(m, 4) - Fraction(n, 2)
            if abs(2*a+n) < 1:
                strings.append(tuple(a+i for i in range(n+1)))
    count = 0
    for k in range(1, 5):
        for family in combinations_with_replacement(strings, k):
            pool = Counter(y for row in family for y in row)
            recovered = []
            while pool:
                x = max(pool, key=lambda z: (abs(z), z))
                n = int(2*abs(x))
                a = x-n if x >= 0 else x
                row = tuple(a+i for i in range(n+1))
                recovered.append(row)
                for y in row:
                    assert pool[y]
                    pool[y] -= 1
                    if not pool[y]:
                        del pool[y]
            assert sorted(recovered) == sorted(family)
            count += 1
    a, b = Fraction(-1, 2), Fraction(1, 2)
    assert Counter((a, b)) == Counter((a, a+1)) and abs(2*a) == abs(2*b) == 1
    assert all((u+v+u-v)//2 == u and (u+v-u+v)//2 == v
               for u, v in product(range(31), repeat=2))
    print("PASS", count, "narrow multisets, boundary ambiguity, 961 sign pairs")



def maximum():
    # At each support, score is the sum of all interval-interior pair incidences.
    # Covers with the same support and different endpoints compete for this maximum.
    grades = tuple(range(-3, 4))
    segments = tuple((i, j) for i in grades for j in grades if i <= j)
    winners = {}
    tested = 0
    tied = 0
    for k in range(1, 5):
        for rows in combinations_with_replacement(segments, k):
            m = tuple(sum(a <= i <= b for a, b in rows) for i in grades)
            score = sum((b-a+1)*(b-a)//2 for a, b in rows)
            ceiling = sum(min(m[i], m[j]) for i in range(7) for j in range(i+1, 7))
            assert score <= ceiling
            tested += 1
            if score == ceiling:
                c = {(i, j): sum(a <= i <= j <= b for a, b in rows)
                     for i, j in segments}
                for i, j in segments:
                    n = c[i, j]-c.get((i-1, j), 0)-c.get((i, j+1), 0)+c.get((i-1, j+1), 0)
                    assert n == rows.count((i, j))
                assert m not in winners
                winners[m] = rows
            elif all(abs(a+b) < 1 for a, b in rows):
                raise AssertionError("a narrow decomposition must be maximal")
            if m == (0, 0, 1, 1, 1, 0, 0):
                tied += 1
    assert tied > 1 and winners[(0, 0, 1, 1, 1, 0, 0)] == ((-1, 1),)
    print("PASS", tested, "monodromy configurations,", len(winners), "distinct maximal decompositions")

if __name__ == "__main__":
    binary_group()
    q_table()
    fibre()
    weights()
    maximum()
