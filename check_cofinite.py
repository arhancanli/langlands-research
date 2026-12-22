"""Independent algebraic controls. No arithmetic lifting theorem is tested."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product


def plus(*rows):
    return tuple(map(sum, zip(*rows)))


def neg(row):
    return tuple(-v for v in row)


def scaled(row, n):
    return tuple(n * v for v in row)


def translate(shift, rows):
    return [plus(shift, row) for row in rows]


def formal_lists():
    # Each root is an independent Laurent variable. Addition of tuples
    # is multiplication of monomials. Put negative terms on the other
    # side before counting to retain all multiplicities.
    roots = [tuple(int(i == j) for i in range(4)) for j in range(4)]
    zero = (0,) * 4
    a, b = plus(*roots[:2]), plus(*roots[2:])
    x = plus(b, neg(a))
    sym = [plus(i, j) for i, j in combinations_with_replacement(roots, 2)]
    wedge = [plus(i, j) for i, j in combinations(roots, 2)]
    end = [plus(i, neg(j)) for i, j in product(roots, repeat=2)]
    u = translate(neg(a), wedge)
    left = (translate(plus(b, scaled(a, -2)), sym)
            + translate(plus(scaled(b, 2), neg(a)), list(map(neg, sym)))
            + u + translate(scaled(x, 2), u) + [x, scaled(x, 2)])
    right = (translate(x, end) + translate(scaled(x, 2), end)
             + [zero, scaled(x, 3)])
    assert Counter(left) == Counter(right)
    print("Two-plane determinant identity:", len(left), "Laurent terms on each side")

    # Substitute an actual line in rank four, keeping all three other
    # roots independent. Then check the equal-determinant specialization.
    vals = [zero] + roots[:3]
    det = plus(*vals)
    right = [plus(i, j) for i, j in combinations(vals, 2)] + [zero, det]
    assert Counter(vals + translate(det, list(map(neg, vals)))) == Counter(right)
    vals = roots[:3] + [plus(a, neg(roots[2]))]
    outer = [plus(i, j, neg(a)) for i, j in combinations(vals, 2)]
    cross = [plus(i, j, neg(a)) for i in vals[:2] for j in vals[2:]]
    assert Counter(outer) == Counter(cross + [zero, zero])
    assert Counter(cross) == Counter(map(neg, cross))
    assert plus(*cross) == zero and zero not in cross
    print("Line identity and both determinant roots checked symbolically")


def strict_cost():
    checks = same_order_contacts = 0
    for n in range(1, 9):
        for h in combinations(range(-4, 5), n):
            d = 1 + h[-1] - h[0]
            low, high = [x - d for x in h], [x + d for x in h]
            for a, b in product(range(n + 1), repeat=2):
                k = a + b
                if not 0 < k < 2 * n:
                    continue
                minimum = sum(sorted(low + high)[:k])
                forward = sum(low[:a]) + sum(high[:b])
                reverse = sum(high[:a]) + sum(low[:b])
                assert min(forward, reverse) >= minimum
                assert forward + reverse > 2 * minimum
                if forward == minimum:
                    same_order_contacts += 1
                checks += 1
    assert same_order_contacts > 0
    print("Opposite assignments:", checks, "strict comparisons")
    print("Repeated-order negative control:", same_order_contacts, "equalities")


def quartet():
    checks = 0
    for a, b, c, d in combinations(range(-25, 26), 4):
        if a + d != b + c:
            continue
        determinant = a + d
        vals = [x + y - determinant for x in (a, d) for y in (b, c)]
        assert len(set(vals)) == 4 and 0 not in vals
        assert sorted(vals) == sorted(-t for t in vals)
        for w in (-3, 7):
            flipped = [(w-x)+(w-y)-(2*w-determinant)
                       for x in (d, a) for y in (c, b)]
            assert sorted(flipped) == sorted(-t for t in vals)
        checks += 1
    print("Mixed quartet test:", checks, "centered pairs of planes")


def span_dimension(vector, operations, p):
    """Close a vector under elementary actions by exact row reduction."""
    pivots = {}
    stack = [vector]
    while stack:
        v = [x % p for x in stack.pop()]
        for j in range(len(v)):
            x = v[j]
            if x == 0:
                continue
            if j in pivots:
                v = [(u - x*y) % p for u, y in zip(v, pivots[j])]
            else:
                pivot = [(u * pow(x, -1, p)) % p for u in v]
                pivots[j] = pivot
                stack.extend(f(pivot) for f in operations)
                break
    return len(pivots)


def actions():
    def operations(pair):
        def action(v):
            out = v[:]
            for a, b in pair:
                out[a] += v[b]
            return out
        return action

    standard = [operations(pair) for pair in (
        ((0, 2), (1, 3)), ((2, 0), (3, 1)),
        ((0, 1), (2, 3)), ((1, 0), (3, 2)))]
    induction = standard[2:] + [lambda v: v[2:] + v[:2]]
    mark = lambda v: [v[0], v[1], -v[2], -v[3]]
    for p in (2, 3, 5):
        checked = 0
        for v in product(range(p), repeat=4):
            if not any(v):
                continue
            assert span_dimension(v, standard, p) == 4
            if p > 2:
                assert span_dimension(v, induction + [mark], p) == 4
            checked += 1
        assert span_dimension([1, 0, 1, 0], induction, p) == 2
        if p == 2:
            assert span_dimension([1, 0, 1, 0], induction + [mark], p) == 2
        print("Orbit spans over F_" + str(p) + ":", checked, "nonzero vectors")
    print("Negative controls for missing inertia and characteristic two passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    formal_lists()
    strict_cost()
    quartet()
    actions()
