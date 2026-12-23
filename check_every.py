"""Finite checks for Solvable base change through rank six. Requires Python 3.9+."""

from collections import Counter
from itertools import permutations, product, combinations
from math import gcd
from pathlib import Path
import runpy
import sys

if not __debug__:
    sys.exit("Use Python without -O so all assertions run.")

# Reuse the Laurent list arithmetic only. No tests from that file run here.
lib = runpy.run_path(str(Path(__file__).with_name("check_sextic.py")))
ListRing, one, zero, end, wedge, x = [lib[k] for k in
                                     ("ListRing", "one", "zero", "end", "wedge", "x")]
a0, a1, b0, b1, b2, b3 = lib["roots"]


def twice(P):
    return P + P


def impose_order(P, order):
    c = Counter()
    for k, m in P.items():
        c[k[:6]+(k[6] % order, k[7])] += m
    return ListRing(c)


def check_virtual_square():
    for reps in [(a0, a1, b0, b1, b2, b3), (a0, a0, a0, b2, b2, b2),
                 (a1, a0, b3, b3.dual(), a0, a0.dual())]:
        A, B = sum(reps[:2], zero), sum(reps[2:], zero)
        a = wedge(A, 2)
        assert A.dual() == A/a
        for U in [B, B+b1+b2, B+b0+b1+b2+b3]:
            R, Y = A+U, A+x*U
            y = x.dual()
            W = R-a*Y.dual()
            Q = x*R**2/a+y*Y**2/a+y*a*R.dual()**2+x*a*Y.dual()**2
            rhs = twice(end(R)+end(Y))-Q+twice((x+y-twice(one))*end(A))
            assert twice(end(W)) == rhs
            assert twice(end(W)) != twice(end(R)+end(Y))-Q
            assert (twice(one)-x-y)*rhs == twice(end((one-x)*W))
    print("PASS virtual square, dual terms and cyclic weight, including repeated roots")


def check_poles():
    # u(k) is the order of each x^k-twisted diagonal. All four squares in Q have
    # order zero. Compute the virtual-square order at every twist independently.
    n = 0
    for order in range(2, 101):
        for step in range(1, order):
            def u(k):
                return int((step*k) % order == 0)
            def o(k):
                return 4*u(k) + 2*(u(k+1)+u(k-1)-2*u(k))
            assert o(0) == 0
            assert o(1) == o(-1) == 2*(1+u(2))
            assert 2*o(0)-o(1)-o(-1) == (-8 if u(2) else -4)
            n += 1
    print("PASS pole orders -8 and -4 for", n, "nontrivial cyclic twists")


def check_signs():
    A, U, V = a0+a1, b0+b1, b2+b3
    B, a = U+V, wedge(A, 2)
    R, Y = A+B, A+x*B
    C = (one-x)*(end(R)+end(Y)-twice(end(A)+end(B)))
    D = (one-x)*((wedge(R, 2)+wedge(Y, 2))/a-twice(one+wedge(B, 2)/a))
    assert not impose_order(C, 2) and not impose_order(D, 2)
    assert impose_order(C, 3) and impose_order(D, 3)
    # Common multiplier on each plane and exchange by the multiplier.
    F, G = b0+a/b0, b1+a/b1
    assert wedge(F+G, 2)/a == twice(one)+F*G/a
    d = wedge(U, 2)/a
    assert wedge(U+a*U.dual(), 2)/a == d+d.dual()+end(U)
    print("PASS both sign cancellations and the two plane-duality formulas")


def check_labels():
    tests = 0
    for u, v, w, z in combinations(range(-18, 19), 4):
        if u+z == v+w:
            assert len({j+k for j, k in product((u, z), (v, w))}) == 4
            tests += 1
    assert len({j+k for j,k in product((0, 2), (3, 5))}) == 3
    swap = (0, 2, 1)
    for pi in permutations(range(3)):
        if all(pi[swap[i]] == swap[pi[i]] for i in range(3)):
            assert pi[0] == 0
    print("PASS", tests, "equal-sum quartets, unequal-sum control and fixed plane")

def multiply(g, h):
    return tuple(g[j] for j in h)


def closure(seed):
    out = {tuple(range(len(next(iter(seed)))))}
    todo = list(out)
    while todo:
        g = todo.pop()
        for h in seed:
            p = multiply(g, h)
            if p not in out:
                out.add(p)
                todo.append(p)
    return frozenset(out)


def subgroups(G, e):
    members = {frozenset([e])}
    todo = list(members)
    while todo:
        H = todo.pop()
        for g in G-H:
            W = closure(H | {g})
            if W not in members:
                members.add(W)
                todo.append(W)
    return members


def cyclic_maps(T, kernels):
    # Enumerate every possible cyclic quotient with a kernel in the subgroup list.
    for U in kernels:
        if not U <= T:
            continue
        if any({multiply(g, h) for h in U} != {multiply(h, g) for h in U} for g in T):
            continue
        size = len(T)//len(U)
        for g in T:
            seq = tuple(range(len(g)))
            code = {}
            for j in range(size):
                for u in U:
                    code[multiply(seq, u)] = j
                seq = multiply(seq, g)
            if len(code) == len(T):
                assert all(code[multiply(u, v)] == (code[u]+code[v]) % size
                           for u, v in product(T, repeat=2))
                yield U, size, code
                break


def check_class_formula():
    terms = labels = 0
    for n, count in [(3, 6), (4, 24)]:
        e = tuple(range(n))
        G = frozenset(permutations(e))
        assert len(G) == count
        Hs = subgroups(G, e)
        assert len(Hs) == {3: 6, 4: 30}[n]
        maps = {T: list(cyclic_maps(T, Hs)) for T in Hs}
        results = []
        for H in Hs:
            if not 2 <= len(G)//len(H) <= 6:
                continue
            orbit = frozenset(frozenset(multiply(g,h) for h in H) for g in G)

            def move(g, point):
                return frozenset(multiply(g, h) for h in point)
            action = {g: {z: move(g, z) for z in orbit} for g in G}
            fixed = {g: sum(y == z for z, y in action[g].items()) for g in G}
            assert sum(fixed.values()) == len(G)
            for g in G:
                gk = e
                positions = list(orbit)
                ncols = len(positions)
                # Propagate actual basis columns by the action and by the Jordan
                # block ((1, 1), (0, 1)), without computing powers in the group.
                columns = [[int(i == j) for i in range(2*ncols)] for j in range(2*ncols)]
                dest = [positions.index(action[g][P]) for P in positions]
                for k in range(1, 7):
                    gk = multiply(gk, g)
                    for j, old in enumerate(columns):
                        v = [0]*(2*ncols)
                        for s, t in enumerate(dest):
                            v[2*t] = old[2*s]+old[2*s+1]
                            v[2*t+1] = old[2*s+1]
                        columns[j] = v
                    assert fixed[gk]*2 == sum(col[j] for j,col in enumerate(columns))
                    labels += 1
            for T in Hs:
                Torbits = {frozenset(action[t][z] for t in T) for z in orbit}
                for U, size, code in maps[T]:
                    expected = 0
                    for O in Torbits:
                        z = next(iter(O))
                        stab = {t for t in T if action[t][z] == z}
                        Uorbits = {frozenset(action[t][w] for t in U) for w in O}
                        trivial = {j for j in range(size)
                                   if all((j*code[t]) % size == 0 for t in stab)}
                        assert len(Uorbits) == len(trivial)
                        assert (1 % size in trivial) == (len(Uorbits) == size)
                        expected += int(stab <= U)
                        terms += 1
                    # Independent fixed-point inner product. The character is primitive
                    # on T/U. Sum its Galois conjugates by exact cyclotomic reduction.
                    units = [i for i in range(size) if gcd(i, size) == 1]
                    traces = Counter()
                    for t in T:
                        for i in units:
                            traces[(i*code[t]) % size] += fixed[t]
                    # Reduce the resulting polynomial modulo Phi_size exactly.
                    rem = [traces[j] for j in range(size)]
                    phi = {1: [-1,1], 2: [1,1], 3: [1,1,1], 4:[1,0,1]}[size]
                    while len(rem) >= len(phi):
                        top = rem[-1]
                        for j, value in enumerate(reversed(phi)):
                            rem[-1-j] -= top*value
                        assert rem.pop() == 0
                    assert rem == [expected*len(T)*len(units)]+[0]*(len(phi)-2)
            results.append(len(orbit))
        assert set(results) == ({2,3,6} if n == 3 else {2,3,4,6})
    print("PASS cyclic pole and fixed-point counts on", terms, "orbits in S3 and S4")
    print("PASS class normalization and fixed points of powers on", labels, "coset tests")


if __name__ == "__main__":
    check_virtual_square()
    check_poles()
    check_signs()
    check_labels()
    check_class_formula()
