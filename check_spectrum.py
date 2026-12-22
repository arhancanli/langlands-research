"""Exact controls for Arthur orbits on the full Hilbert spectrum."""
from collections import Counter
from functools import lru_cache
from itertools import product


def parts(n, largest):
    if not n:
        yield ()
    for x in range(min(n, largest), 0, -1):
        for tail in parts(n - x, x):
            yield (x,) + tail


def weights(shape):
    return Counter(j for n in shape for j in range(1-n, n, 2))


def reconstruction(shape, w):
    # q=4. Store the absolute eigenvalues as exact powers of two.
    n = sum(shape)
    for degree in (1, 2, 5, 18):
        exponents = [j * degree for j in w.elements()]
        assert len(exponents) == n
        # Recover each longest string and peel it off, allowing collisions.
        packed = Counter(exponents)
        lengths = []
        while packed:
            end = max(packed)
            assert end >= 0 and end % degree == 0
            lengths.append(end // degree + 1)
            for a in range(-end, end+1, 2*degree):
                assert packed[a] > 0
                packed[a] -= 1
                if not packed[a]:
                    del packed[a]
        assert tuple(lengths) == shape


def smaller(a, b):
    return all(i <= j for i, j in zip(a, b))


@lru_cache(None)
def local(V):
    # Dimension of the negative and positive eigenspaces at each group element.
    return tuple(sum(c for i, c in enumerate(V) if (bin(i & g).count("1") % 2) == s)
                 for g in range(4) for s in range(2))


def reps(n):
    return [(a, b, c, n-a-b-c) for a in range(n+1) for b in range(n-a+1)
            for c in range(n-a-b+1)]


def exhaustive(top):
    # Enumerate every pair of representations, independently of the construction.
    pairs = bad = 0
    for a in range(top+1):
        for b in range(a+1):
            failures = 0
            for V, W in product(reps(b), reps(a)):
                pairs += 1
                if smaller(local(V), local(W)) and not smaller(V, W):
                    failures += 1
            assert bool(failures) == (b > 0 and a-b >= 2), (a, b, failures)
            bad += failures
    print(f"All {pairs} ordered Klein group module pairs through dimension {top}")
    print(f"{bad} pairs pass every element test and fail the common summand test")


def counterexample(w, j, n):
    b = w[j+2]
    d = w[j] - b
    assert d >= 2 and b >= 1
    # Multiplicities of the four Klein characters, indexed by two bits.
    V = {a: (m, 0, 0, 0) for a, m in w.items()}
    for a in range(-j, j+1, 2):
        V[a] = (b-1 + w[a]-w[j], d-1, 1, 1)
    assert all(sum(v) == w[a] and V[-a] == v for a, v in V.items())
    for a in range(max(w)+1):
        S, T = V.get(a+2, (0,)*4), V.get(a, (0,)*4)
        assert smaller(local(S), local(T))
        assert smaller(S, T) == (a != j)
    # Lift the two cyclic factors to order r and impose determinant one.
    r = 2 * (n & -n)
    for g in (1, 2):
        det = sum(local(v)[2*g+1] for v in V.values()) * (r//2)
        twist = next(x for x in range(r) if (det+n*x) % r == 0)
        assert sum(sum((twist + (r//2)*int(bool(i & g))) * m
                       for i, m in enumerate(v)) for v in V.values()) % r == 0


def classification(limit):
    total = negative = witnesses = 0
    first = None
    for n in range(1, limit+1):
        for shape in parts(n, n):
            w = weights(shape)
            reconstruction(shape, w)
            total += 1
            failing = {p-1 for p in set(shape) if shape.count(p) > 1
                       and any(t > p and (t-p) % 2 == 0 for t in shape)}
            assert failing == {a for a in range(n) if w[a+2] and w[a]-w[a+2] >= 2}
            if failing:
                negative += 1
                if first is None:
                    first = shape
                for j in sorted(failing):
                    counterexample(w, j, n)
                    witnesses += 1
    assert first == (3, 1, 1)
    print(f"All {total} partitions through size {limit}, {4*total} grading reconstructions")
    print(f"{negative} excluded shapes, {witnesses} explicit failures with determinant correction")
    print("First failure", first)


if __name__ == "__main__":
    exhaustive(11)
    classification(22)
