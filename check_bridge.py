"""Finite controls for translations, critical ranks and chamber changes.

Run with python3 -I check_bridge.py. Uses only the standard library.
The signed-order graph is computed without assuming chamber connectivity.
"""
from itertools import permutations, product
from math import factorial


def partitions(n, cap=None):
    if n == 0:
        yield ()
    else:
        for d in range(min(n, cap or n), 0, -1):
            for p in partitions(n - d, d):
                yield (d,) + p


def weight_checks():
    strings = pairs = prefixes = 0
    for n in range(1, 19):
        records = []
        for p in partitions(n):
            r = tuple(sum(max(0, d - i) for d in p) for i in range(1, n))
            e = sum(w*w for d in p for w in range(1-d, d, 2))
            assert e == sum(2*i*t for i, t in enumerate(r, 1))
            assert e == sum((d**3-d)//3 for d in p)
            records.append((r, e))
            strings += 1
            if n <= 13:
                for lengths in product(*(range(d+1) for d in p)):
                    h = sum(sum(range(d-1, d-1-2*t, -2)) for d, t in zip(p, lengths))
                    assert h == sum(t*(d-t) for d, t in zip(p, lengths))
                    assert (h == 0) == all(t in (0,d) for d, t in zip(p, lengths))
                    prefixes += 1
        for i, (r, e) in enumerate(records):
            for s, f in records[i+1:]:
                if all(a >= b for a, b in zip(r, s)):
                    assert e > f
                    pairs += 1
    print("Jordan partitions", strings, "strict comparable pairs", pairs)
    print("raising-stable coordinate subspaces", prefixes)


def signature(w, tags, k):
    # w is the descending signed order of the coordinates, with positive
    # entries in that signed basis. Read w followed by -reverse(w).
    z = tuple(x for x in w if tags[abs(x)] == 0)
    both = w + tuple(-x for x in reversed(w))
    return (z,) + tuple(tuple(x for x in both if x > 0 and tags[x] == a)
                        for a in range(1, k+1))


def unit_steps(w, tags):
    # Adjacent swap crosses a signed difference. Vanishing of its class
    # is precisely the obstruction to declaring this crossing a unit.
    for i in range(1, len(w)):
        x, y = w[i-1], w[i]
        if tags[abs(x)] * (1 if x > 0 else -1) != tags[abs(y)] * (1 if y > 0 else -1):
            yield w[:i-1] + (y,x) + w[i+1:]
    if tags[abs(w[-1])] != 0:
        yield w[:-1] + (-w[-1],)


def chamber_checks():
    total = components = configurations = 0
    for n in range(1, 6):
        chambers = {tuple(a*b for a,b in zip(p,s))
                    for p in permutations(range(1,n+1))
                    for s in product((-1,1), repeat=n)}
        assert len(chambers) == factorial(n)*2**n
        for z in range(n+1):
            for groups in partitions(n-z):
                configurations += 1
                k = len(groups)
                tags = [0]*(z+1)
                for a, count in enumerate(groups,1):
                    tags += [a]*count
                unseen = set(chambers)
                signatures = set()
                while unseen:
                    start = unseen.pop()
                    sig = signature(start, tags, k)
                    assert sig not in signatures
                    signatures.add(sig)
                    comp = {start}
                    todo = [start]
                    while todo:
                        w = todo.pop()
                        assert signature(w, tags, k) == sig
                        for u in unit_steps(w, tags):
                            if u in unseen:
                                unseen.remove(u)
                                comp.add(u)
                                todo.append(u)
                            else:
                                assert u in comp
                    whole = sum(sig[1:], ())
                    assert whole+sig[0] in comp
                    assert sig[0]+whole in comp
                    for a in range(1, k+1):
                        rest = sum(sig[1:a]+sig[a+1:], ()) + sig[0]
                        assert sig[a]+rest in comp
                        assert tuple(-i for i in reversed(sig[a]))+rest in comp
                    total += len(comp)
                components += len(signatures)
                count = factorial(z)*2**z
                for d in groups:
                    count *= factorial(d)
                assert len(signatures) == count
    print("signed chamber configurations", configurations, "vertices", total,
          "connected components", components)


def relation_checks():
    # Reduce exponents before complex powering to keep even large
    # exponents in the exact Gaussian units, with no trig round-off.
    def unit_power(v, n):
        return (1,v,v*v,v*v*v)[n % 4]
    samples = 0
    for a,b in product(range(1,7),repeat=2):
        for z,u in product((1,-1,1j,-1j),repeat=2):
            c = z**a / u**b
            for m in range(1,20):
                terms = [unit_power(c,-i)*unit_power(z,a*i)*unit_power(u,b*(m-i)) for i in range(m)]
                assert sum(terms) == m*unit_power(u,b*m)
                assert sum(abs(unit_power(c,-i))**2 for i in range(m)) == m
                samples += 1
    print("two-direction equalities", samples)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimization so that assertions execute.")
    weight_checks()
    chamber_checks()
    relation_checks()
