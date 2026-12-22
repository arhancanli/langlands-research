"""Exact finite tests for selected arguments in the spherical multiplicity draft."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations, product
from math import factorial


def rank(a):
    """Row elimination over Q. The test weights may have either sign."""
    a = [list(map(Fraction, r)) for r in a]
    row = 0
    for j in range(len(a[0])):
        i = next((i for i in range(row, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[i], a[row] = a[row], a[i]
        pivot = a[row]
        for i in range(row + 1, len(a)):
            factor = a[i][j] / pivot[j]
            a[i] = [x - factor * y for x, y in zip(a[i], pivot)]
        row += 1
    return row


def mixed():
    counts = Counter()
    cases = 0
    for n in range(1, 6):
        left = [[t**j for t in range(1, n+1)] for j in range(n+1)]
        right = [[(-t)**j for t in range(1, n+1)] for j in range(n+2)]
        assert rank(left) == rank(right) == n
        for weights in product((-1, 0, 1), repeat=n):
            a = [[sum(x*w*y for x,w,y in zip(u, weights, v))
                  for v in right] for u in left]
            r = rank(a)
            assert r == sum(x != 0 for x in weights)
            if sum(weights) == 0 and r:
                assert a[0][0] == 0
                counts[r] += 1
            cases += 1
    assert counts[2] and counts[4]
    print("Mixed matrices", cases, "including", sum(counts.values()),
          "with a zero signed total and positive rank")


# A negative value means multiplication by the central minus one.
# The four positive representatives 1, 2, 3, 4 are 1, i, j, k.
Q = tuple(range(1, 5)) + tuple(range(-4, 0))
TABLE = ((1, 2, 3, 4), (2, -1, 4, -3),
         (3, -4, -1, 2), (4, 3, -2, -1))


def mul(x, y):
    return (1 if x*y > 0 else -1)*TABLE[abs(x)-1][abs(y)-1]


def inv(x):
    return x if abs(x) == 1 else -x


def quaternion_cover():
    assert all(mul(mul(x, y), z) == mul(x, mul(y, z)) for x,y,z in product(Q, repeat=3))
    count = Counter()
    count_aut = 0
    for i, j in permutations(Q, 2):
        if min(abs(i), abs(j)) == 1 or abs(i) == abs(j):
            continue
        theta = {1: 1, 2: i, 3: j, 4: mul(i, j)}
        theta.update({-x: -v for x,v in list(theta.items())})
        assert all(theta[mul(x, y)] == mul(theta[x], theta[y]) for x,y in product(Q, repeat=2))
        count_aut += 1

        def act(g, x):
            return mul(mul(g, x), inv(theta[g]))

        orbit = {x: frozenset(act(g, x) for g in Q) for x in Q}
        base = {x: frozenset(map(abs, orbit[x])) for x in Q}
        reps = sorted({min(b) for b in base.values()})
        # Project the delta functions first to twisted invariants and
        # then to odd central character. Normalization does not affect rank.
        rows = [[sum((act(g, x) == t) - (act(g, x) == -t) for g in Q)
                 for x in reps] for t in Q]
        good = 0
        for col, x in enumerate(reps):
            commutes = all(act(g, x) == x for g in Q if abs(act(g, x)) == x)
            free = orbit[x] != orbit[-x]
            visible = any(row[col] for row in rows)
            assert commutes == free == visible
            good += int(free)
        assert rank(rows) == good
        count[len(reps), good] += 1
        if theta == {x: x for x in Q}:
            assert (len(reps), good) == (4, 1)
    assert count_aut == 24
    print("Quaternion double cover", count_aut, "automorphisms")
    print("  (base classes, visible classes) frequencies", sorted(count.items()))


def unordered_powers():
    # Observe z^d and z^(d+1) each modulo inversion. Outside torsion
    # the two Weyl signs must agree. A grid can contain exceptions.
    cases = bad = 0
    for d in range(1, 10):
        for n in range(2, 121):
            def invclass(i):
                return min(i % n, -i % n)

            pre, post = set(), defaultdict(set)
            for i in range(n):
                pre.add((d*i % n, (d+1)*i % n))
                post[invclass(d*i), invclass((d+1)*i)].add(invclass(i))
            assert len(pre) == n
            for fiber in post.values():
                cases += 1
                if len(fiber) > 1:
                    bad += 1
                    assert all(2*d*(d+1)*i % n == 0 for i in fiber)
            if (d, n) == (2, 12):
                assert post[2, 3] == {1, 5}
    print("Consecutive powers modulo inversion", cases, "fibers,", bad,
          "exceptional fibers all on the predicted torsion set")


def effective_groups():
    # S_n acting on a torus with one fixed coordinate and n-1 moving
    # coordinates. Only the stabilizer of that family contributes.
    for n in range(3, 8):
        s = tuple(range(n))
        points = [x for x in permutations(s) if x[0] == 0]
        assert len(points) == factorial(n-1)
        # Prior identification by cyclic rotation of the remaining coordinates.
        orbits = {min(p[i:]+p[:i] for i in range(len(p))) for p in
                  (x[1:] for x in points)}
        assert len(orbits) * (n-1) == len(points)
    print("Affine family counts for symmetric groups of degrees 3 through 7 verified")


def curve_values():
    pts = [(x,y) for x,y in product(range(5),repeat=2) if (y*y-x*x*x+x) % 5 == 0]
    assert (1,0) in pts and (2,1) in pts
    squares = {i*i % 5 for i in range(5)}
    assert 1 in squares and 2 not in squares
    # Traces of x and -x rotations on the ambient three-space sum to 2.
    # The two reflection traces sum to -2.
    for n in range(1, 61):
        observed = {(min(i,2*n-i), min((i+n) % (2*n), (n-i) % (2*n)))
                    for i in range(2*n)}
        assert (n,0) in observed and (0,n) in observed and (n,n) not in observed
    print("Two rational Frobenius signs over F5 and separation on 60 even grids verified")


def atom_on_curve():
    # O(2) in SO(3) by adjoining the determinant. All reflections
    # have ambient angle pi, shared by one point of the rotation torus.
    for n in range(3, 401):
        mass = Counter()
        for i in range(n):
            mass[Fraction(min(i, n-i), n)] += 1
            mass[Fraction(1, 2)] += 1
        assert sum(mass.values()) == 2*n
        atom = Fraction(mass[Fraction(1, 2)], 2*n)
        assert atom == Fraction(1, 2) + Fraction(int(n % 2 == 0), 2*n)
    print("Rotation and reflection collision at pi verified on 398 grids")
    print("  Reflection contribution 1/2, rotation contribution at most 1/(2n)")


if __name__ == "__main__":
    mixed()
    quaternion_cover()
    unordered_powers()
    effective_groups()
    curve_values()
    atom_on_curve()
    print("PASS. Finite controls only.")
