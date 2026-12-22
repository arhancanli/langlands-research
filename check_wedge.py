"""Independent finite controls for the rank-five exterior-square draft.

The unbounded pattern statements are in WedgeClassification.lean.
No calculation here tests a lifting theorem or an automorphic identity.
"""
from collections import deque
from itertools import combinations, permutations, product


def forbidden(u, v):
    return (v == 1 and u != 3) or (u == v + 3 and 2 <= v <= 4)


def witness(a, b):
    if a == 1 and b >= 4:
        return (0, 2), (0, b)
    if a == 2 and b >= 4:
        return (0, 1), (0, b)
    if a == 3 and b >= 12:
        return (0, 1, 2, 6, 7, 8), (0, 4, 8, b, b + 4, b + 8)
    if a >= 4 and b >= a + 4:
        return range(4), (0, a, b, a + b)
    return None


def masks(tile):
    """Existence of a finite nonempty pattern by reachability.

    The mask records occupied sites at and after the cursor. The residue
    counts the current run of occupied sites modulo four. The cursor can
    cross a vacancy exactly at an interval boundary. Every valid return
    to the empty state gives a finite solution and conversely.
    """
    bitset = sum(1 << x for x in tile)
    pending = deque([(bitset >> 1, 1)])
    seen = set(pending)
    while pending:
        occupied, run = pending.popleft()
        if (occupied, run) == (0, 0):
            return True, len(seen)
        options = []
        if occupied & 1 or run == 0:
            options.append(occupied)
        if not occupied & bitset:
            options.append(occupied | bitset)
        for new in options:
            state = new >> 1, (run + (new & 1)) % 4
            if state not in seen:
                pending.append(state)
                seen.add(state)
    return False, len(seen)


def dies(a, b, limit):
    # Keep whole histories. Do not prune a branch for a future collision.
    histories = [((1,), (1,))]
    for i in range(1, limit + 1):
        current = []
        for t, u in histories:
            left = sum(t[i - k] for k in (a, b, a + b) if k <= i)
            right = sum(u[-3:])
            for x, y in product(range(2), repeat=2):
                if left + x == right + y <= 1:
                    current.append((t + (x,), u + (y,)))
        if not current:
            return i
        histories = current
    return None


def patterns():
    total = passed = states = searched = 0
    for u in range(2, 101):
        for v in range(1, u):
            a, b = u - v, u + v
            shape = (0, a, b, a + b)
            pair = witness(a, b)
            total += 1
            assert (pair is None) == forbidden(u, v)
            if pair:
                passed += 1
                t, w = pair
                left = sorted(x + y for x in shape for y in t)
                right = sorted(x + y for x in range(4) for y in w)
                assert len(set(left)) == len(left) and left == right
            if u <= 12:
                value, count = masks(shape)
                assert value == (pair is not None)
                searched += 1
                states += count
    print("Explicit supports through u = 100:", total, "pairs,", passed, "positive")
    print("Occupied-site search through u = 12:", searched, "pairs,", states, "states")
    checks = [(1, 3, 3), (3, 5, 5), (3, 7, 9), (3, 9, 9), (3, 11, 39)]
    for a, b, limit in checks:
        end = dies(a, b, limit)
        assert end is not None and end <= limit
        print("No prefix at position", end, "for steps", a, b)


def pair_sums():
    cases = regular = 0
    for a, b, c, d in combinations(range(-18, 19), 4):
        sums = [x + y for x, y in combinations((a, b, c, d), 2)]
        condition = len(set(sums)) == 6
        assert condition == (b - a != d - c)
        assert all(x + y == a + b + c + d for x, y in zip(sums, reversed(sums)))
        if a + b + c + d == 0:
            assert condition == (0 not in sums)
        cases += 1
        regular += int(condition)
    print("Pair sums on ordered quartets:", cases, "cases,", regular, "regular")


def difference(matrix, target, source, p):
    # Compute gBg^t by actual row and column additions.
    out = [row[:] for row in matrix]
    for k in range(4):
        out[target][k] += out[source][k]
    for k in range(4):
        out[k][target] += out[k][source]
    return [[(x - y) % p for x, y in zip(new, old)]
            for new, old in zip(out, matrix)]


def extraction():
    for p in (2, 3):
        count = 0
        for upper in product(range(p), repeat=6):
            matrix = [[0] * 4 for _ in range(4)]
            for (x, y), z in zip(combinations(range(4), 2), upper):
                matrix[x][y], matrix[y][x] = z, -z % p
            for i, j, k in permutations(range(4), 3):
                out = difference(difference(matrix, k, i, p), i, j, p)
                expected = [[0] * 4 for _ in range(4)]
                expected[k][i] = matrix[i][j]
                expected[i][k] = matrix[j][i]
                assert out == expected
                count += 1
        print("Transvection differences over F_" + str(p) + ":", count, "checks")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    patterns()
    pair_sums()
    extraction()
