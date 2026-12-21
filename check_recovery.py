"""Exact checks of the subgroup criterion in claims/upgrade.pdf.
No database or computer algebra package is required.
"""
from collections import Counter
from itertools import permutations, product
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Assertions are part of this check")


class Group:
    def __init__(self, name, perms):
        self.name = name
        perms = sorted(set(perms))
        self.perms = perms
        lookup = {p: i for i, p in enumerate(perms)}
        self.all = frozenset(range(len(perms)))
        self.table = [[lookup[tuple(g[j] for j in h)] for h in perms] for g in perms]
        self.inv = [row.index(0) for row in self.table]
        assert perms[0] == tuple(range(len(perms[0])))
        self.conj = [[self.table[self.table[x][y]][self.inv[x]]
                      for y in self.all] for x in self.all]

    def extend(self, H, x):
        # Left cosets of H, found by adjoining x and closing under H on the right.
        if x in H:
            return H
        out = set(H)
        todo = [x]
        while todo:
            y = todo.pop()
            if y in out:
                continue
            for h in H:
                z = self.table[y][h]
                out.add(z)
                t = self.table[z][x]
                if t not in out:
                    todo.append(t)
        return frozenset(out)

    @lru_cache(None)
    def subs(self):
        triv = frozenset([0])
        seen = {triv}
        todo = [triv]
        while todo:
            H = todo.pop()
            missing = set(self.all - H)
            while missing:
                x = missing.pop()
                # Every element of H x H gives the same generated subgroup.
                for y in H:
                    missing.difference_update(self.table[self.table[y][x]][z] for z in H)
                J = self.extend(H, x)
                assert len(self.all) % len(J) == 0 and len(J) % len(H) == 0
                if J not in seen:
                    todo.append(J)
                    seen.add(J)
        return seen

    @lru_cache(None)
    def derived(self, H):
        out = frozenset([0])
        for a in H:
            for b in H:
                out = self.extend(out, self.table[self.conj[a][b]][self.inv[b]])
        assert out <= H
        return out

    @lru_cache(None)
    def subnormal_chain(self, H, D):
        # Normal closure of H in each successive group. This reaches H
        # exactly when H is subnormal.
        if H == D:
            return True
        K = H
        for d in D:
            for h in H:
                K = self.extend(K, self.conj[d][h])
        if K == D:
            return False
        return self.subnormal_chain(H, K)

    def class_test(self, A, B):
        assert A <= B <= self.all and A in self.subs() and B in self.subs()
        assert self.derived(A) == {0} and len(B) <= 3 * len(A)
        assert all(self.conj[g][n] in N for N in (A, B) for g in self.all for n in N)
        counts = Counter()
        for D in self.subs():
            for g in D:
                H = self.extend(A & D, g)
                J = self.extend(B & D, g)
                assert g in H and H <= J <= D and self.subnormal_chain(J, D)
                assert len(J) <= 3 * len(H)
                orbit = {self.conj[a][g] for a in A & D}
                coset = {self.table[g][d] for d in self.derived(H)}
                assert orbit == coset
                counts[len(J)//len(H)] += 1
        print("PASS", self.name, "order",len(self.all),"subgroups",len(self.subs()),
              "subgroup-element pairs",sum(counts.values()),"indices",sorted(counts.items()))
        return len(self.subs()), sum(counts.values())

    def obstruction(self, exponent, max_index):
        # V the deleted permutation representation. Verify that V and its
        # twist by the quotient character agree on every allowed test.
        D = self.all
        t = [sum(i == j for i, j in enumerate(x)) - 1 for x in self.perms]
        assert sum(x*x for x in t) == len(D)
        assert any(t[g] and exponent[g] for g in D)
        assert all(exponent[self.table[g][h]] == (exponent[g]+exponent[h])%(2 if len(D)==24 else 3)
                   for g in D for h in D)
        tested = set()
        for J in self.subs():
            if not self.subnormal_chain(J,D):
                continue
            for H in self.subs():
                if H <= J and len(J) <= max_index * len(H):
                    tested.add(H)
        for H in tested:
            C = self.derived(H)
            for g in H:
                if exponent[g]:
                    assert sum(t[self.table[g][x]] for x in C) == 0
        print("PASS negative control", self.name, "tested subgroups",len(tested),
              "maximum index",max_index,"nonmatching elements",
              sum(bool(t[g] and exponent[g]) for g in D))


def joined(p,q):
    return p + tuple(len(p)+i for i in q)


def affine(p):
    return [tuple((a*i+b)%p for i in range(p)) for a in range(1,p) for b in range(p)]


def s7():
    sym = lambda n: list(permutations(range(n)))
    models = []
    D = Group("S4 x S3", (joined(g,h) for g,h in product(sym(4),sym(3))))
    def signed(p):
        return sum(p[i] > p[j] for i in range(len(p)) for j in range(i+1,len(p))) % 2
    normal = lambda p: (sum(p[i] == i for i in range(4)) in (0,4) and signed(p[:4])==0)
    A = frozenset(i for i,p in enumerate(D.perms) if normal(p) and not signed(p[4:]))
    B = frozenset(i for i,p in enumerate(D.perms) if not signed(p[:4]) and not signed(p[4:]))
    models.append(D.class_test(A,B))
    D = Group("S3 wreath S2", (tuple((j+3*flip)%6 for j in joined(p,q))
                    for p,q,flip in product(sym(3),sym(3),[0,1])))
    A = frozenset(i for i,p in enumerate(D.perms) if p[0]<3 and not signed(p[:3]) and not signed(p[3:]))
    models.append(D.class_test(A,A))
    for p in (5,7):
        D = Group("AGL(1,%d)"%p + (" x S2" if p==5 else ""),
              (joined(g,h) for g,h in product(affine(p),sym(7-p))))
        A = frozenset(i for i,q in enumerate(D.perms) if (q[1]-q[0])%p == 1)
        models.append(D.class_test(A,A))
    print("PASS four ambient models", sum(a for a,b in models), "subgroups with repeats,",
          sum(b for a,b in models),"pairs")
    D = Group("S4",sym(4))
    D.obstruction([signed(p) for p in D.perms],1)


def f8mul(a,b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        a = (a << 1) ^ (11 if a & 4 else 0)   # X^3 + X + 1
        b >>= 1
    return out


def gamma8():
    perms = {}
    for a,b,j in product(range(1,8),range(8),range(3)):
        p = list(range(8))
        for _ in range(j):
            p = [f8mul(x,x) for x in p]
        perms[tuple(f8mul(a,x)^b for x in p)] = j
    D = Group("AΓL(1,8)",perms)
    assert len(D.all)==168
    D.obstruction([perms[p] for p in D.perms],4)


if __name__=="__main__":
    s7()
    gamma8()
