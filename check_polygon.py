"""Exact arithmetic controls for the polygon criterion and its finite test ring."""
from fractions import Fraction as Q
from itertools import accumulate, permutations, product
from math import floor


def compositions(n):
    if not n:
        yield ()
    for k in range(1, n + 1):
        for rest in compositions(n - k):
            yield (k,) + rest


def ranks(d):
    r = range(len(d))
    return [(s, sum(d[i] for i in s))
            for mask in range(1, 1 << len(d))
            for s in [tuple(i for i in r if mask >> i & 1)]]


def vertex(d, H, perm):
    result = [0] * len(d)
    a = 0
    for i in perm:
        result[i] = H[a + d[i]] - H[a]
        a += d[i]
    return tuple(result)


def mass_gaps(x, d, H):
    return [sum(x[i] for i in s) - H[D] for s, D in ranks(d)] + [H[-1] - sum(x)]


def scalar(order, d, x, H):
    # The inducing order is opposite to the order used to assign jumps.
    n = sum(d)
    a = 0
    for i in reversed(order):
        k = d[i]
        smooth = x[i] - Q(k * (n - 1), 2)
        modulus = -Q(k * (n - k - 2 * a), 2)
        coinvariants = sum(Q(j - 1) - H[j] + H[j-1]
                            for j in range(n-a-k+1, n-a+1))
        assert smooth + modulus + coinvariants == 0
        a += k
    assert a == n


def tests(d, x, H):
    n = sum(d)
    for s, D in ranks(d):
        # Coset count, normalized modulus, algebraic lattice scalar and smooth factors.
        val = D * (n-D) - Q(D * (n-D), 2) + Q(D * (D-1), 2) - H[D]
        val += sum(x[i] - Q(d[i] * (n-1), 2) for i in s)
        assert val == sum(x[i] for i in s) - H[D] >= 0
        if D == n:
            inverse = H[n] - sum(x)
            assert inverse == -val == 0


def minimum_and_remainders(d, m, H, vertices):
    r = len(d)
    prices = tuple(Q(j, k) for j, k in zip(m, d))
    order = sorted(range(r), key=prices.__getitem__, reverse=True)
    y = vertex(d, H, order)
    cost = lambda p, x: sum(a*b for a, b in zip(p, x))
    assert cost(prices, y) == min(cost(prices, x) for x in vertices)
    # Remove integral powers of the prefix monomials and their scalar valuations.
    rem = list(m)
    constant = Q(0)
    for j, i in enumerate(order):
        step = prices[i] - (prices[order[j+1]] if j+1 < r else 0)
        power = floor(step)
        assert power >= 0 or j == r-1
        prefix = order[:j+1]
        for t in prefix:
            rem[t] -= power * d[t]
        constant += power * H[sum(d[t] for t in prefix)]
    assert all(0 <= e < r*k for e, k in zip(rem, d))
    new = tuple(Q(e, k) for e, k in zip(rem, d))
    assert all(new[i] >= new[j] for i, j in zip(order, order[1:]))
    assert cost(prices, y) == cost(new, y) + constant
    assert cost(new, y) == min(cost(new, x) for x in vertices)


def positive():
    nc = nv = nt = nm = 0
    for n in range(1, 7):
        # Two labels, with unequal spacings, negative jumps and half-integer averages.
        h = [Q((j*j - 7) + (3*j - 4), 2) for j in range(n)]
        H = list(accumulate(h, initial=Q(0)))
        for d in compositions(n):
            nc += 1
            r = len(d)
            vv = []
            for order in permutations(range(r)):
                y = vertex(d, H, order)
                scalar(order, d, y, H)
                tests(d, y, H)
                vv.append(y)
                nv += 1
                nt += 2**r
            assert len(set(vv)) == len(vv)
            bary = tuple(sum(col) / len(vv) for col in zip(*vv))
            assert min(mass_gaps(bary, d, H)) == 0
            # Enumerate short vectors and include larger mixed signs and negative total powers.
            samples = list(product((-1, 0, 1), repeat=r)) if r <= 4 else []
            samples += [tuple((i*i + k*i + k) % 21 - 10 for i in range(r)) for k in range(21)]
            for m in sorted(set(samples)):
                minimum_and_remainders(d, m, H, vv)
                nm += 1
    print("Ordered compositions through rank 6", nc)
    print("Vertices with all Levi central cancellations", nv)
    print("Subset valuation identities including inverse", nt)
    print("Exact Laurent minima and finite module remainders", nm)


def negative():
    H = (0, -1, -1, 1, 5, 12)
    d = (2, 1, 2)
    assert vertex(d, H, (0, 1, 2)) == (-1, 2, 11)
    assert min(mass_gaps((2, 2, 8), d, H)[:-2]) > 0
    assert mass_gaps((-2, 7, 7), d, H)[0] == -1
    diff = mass_gaps((3, 3, 9), d, H)
    assert min(diff[:-1]) > 0 and diff[-1] == -3
    # Sorting exponents without their rank denominators can miss the minimum.
    d, H = (3, 1), (0, 0, 1, 3, 6)
    u, w = vertex(d, H, (0, 1)), vertex(d, H, (1, 0))
    assert Q(2, 3)*u[0] + u[1] > Q(2, 3)*w[0] + w[1]
    # X^(p-1)-1 vanishes on all residue units in F_p, but not on F_9^x (p=3).
    assert all((x*x-1) % 3 == 0 for x in (1, 2))
    # The class of X in F_3[X]/(X^2+1) has square -1.
    assert (-1-1) % 3 != 0
    print("Negative controls passed for subset, inverse, price order and residue degree")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    positive()
    negative()
