"""Exact finite-group controls for claims/permutation.pdf.

Call with python3 -I check_permutation.py. All imports are from the standard
library or the companion checker. The analytic and globalization steps are
outside this calculation.
"""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Assertions are required")
tests = run_path(str(Path(__file__).with_name("check_recovery.py")))
Group, f8mul = tests["Group"], tests["f8mul"]


def rank(rows):
    pivots = {}
    for row in set(map(tuple, rows)):
        v = list(map(Fraction, row))
        for i in range(len(v)):
            if not v[i]:
                continue
            if i not in pivots:
                pivots[i] = [a/v[i] for a in v]
                break
            v = [a-v[i]*b for a,b in zip(v,pivots[i])]
    return len(pivots)


def pairs():
    G = Group("four pairs", (tuple(2*p[j//2]+((j%2)^s[j//2]) for j in range(8))
                for p,s in product(permutations(range(4)), product(range(2),repeat=4))))
    assert len(G.all) == 384
    subs = G.subs()
    assert len(subs) == 1659
    z = G.perms.index(tuple(j^1 for j in range(8)))
    summary = Counter()
    for J in subs:
        # A non-generator lies in a proper normal subgroup. By induction
        # its character difference is already zero.
        A = G.derived(J)
        classes = {}
        reps = []
        for x in J:
            if x in classes or G.extend(A,x) != J:
                continue
            for y in J:
                classes[G.conj[y][x]] = len(reps)
            reps.append(x)
        if len(reps)<=1:
            summary["zero or one generator class"] += 1
            continue
        rows = []
        for degree in range(1,5):
            for H in subs:
                if degree*len(H) != len(J) or not H <= J:
                    continue
                B = G.derived(H)
                left = set(H) & set(classes)
                while left:
                    g = left.pop()
                    coset = {G.table[g][b] for b in B}
                    assert coset <= classes.keys()
                    counts = Counter(classes[x] for x in coset)
                    rows.append(tuple(counts[i] for i in range(len(reps))))
                    left.difference_update(coset)
            if rank(rows) == len(reps):
                break
        if rank(rows) == len(reps):
            summary["induction index %d"%degree] += 1
            continue
        # These groups need the binary test. Identify the central double
        # cover and certify that the missing direction is antisymmetric.
        assert len(J)==48 and z in A and len(reps)==3 and rank(rows)==2
        projection = {tuple(G.perms[x][2*i]//2 for i in range(4)) for x in J}
        assert len(projection)==24
        def order(x):
            return len(G.extend(frozenset([0]),x))
        eight = [i for i,x in enumerate(reps) if order(x)==8]
        assert len(eight)==2
        i,j = eight
        assert classes[G.table[z][reps[i]]] == j
        assert all(row[i]==row[j] for row in rows)
        # The two characters are opposites and nonzero on those two
        # equal-sized classes, zero on the third. Ignore the common scale.
        extra = tuple((k==i)-(k==j) for k in range(len(reps)))
        assert rank(rows+[extra]) == len(reps)
        summary["binary needed"] += 1
    assert summary["binary needed"]==8
    print("PASS four pairs,",len(subs),"subgroups,",sorted(summary.items()))


def trace(spectrum,j):
    # Count roots as exponents of exp(pi i/3). The inputs are reciprocal.
    data = Counter(a*j%6 for a in spectrum)
    assert data[1]==data[5] and data[2]==data[4]
    return data[0] - data[3] + data[1] - data[2]


def seven():
    observed = Counter()
    for a,b,j in product(range(1,8),range(8),[1,2]):
        p = list(range(8))
        for _ in range(j):
            p = [f8mul(x,x) for x in p]
        p = [f8mul(a,x)^b for x in p]
        q = list(range(8))
        traces = []
        for _ in range(6):
            q = [p[x] for x in q]
            traces.append(sum(x==i for i,x in enumerate(q))-1)
        assert q==list(range(8))
        observed[tuple(traces)] += 1
    assert observed == Counter({(1,1,7,1,1,7):56, (-1,1,-1,1,-1,7):56})
    # Exhaust all reciprocal lists, including lists without the determinant constraint.
    checked = 0
    collisions = []
    for a,b,c,d in product(range(8),range(8),range(4),range(4)):
        if a+b+2*(c+d)!=7:
            continue
        S = [0]*a+[3]*b+[1,5]*c+[2,4]*d
        for target in observed:
            if trace(S,3) != target[2]:
                continue
            checked += 1
            got = tuple(trace(S,j) for j in range(1,7))
            for i,(u,v) in enumerate(zip(got,target),1):
                assert u*u >= v*v
                assert (u*u==v*v)==(u==v)
                if i%3==0:
                    assert u==v
                else:
                    assert (u-v)%3==0
            if got[0]==target[0] and got!=target:
                assert got[1]!=target[1]
                collisions.append((S,got,target))
    assert collisions == [([0,0,0,3,3,3,3],(-1,7,-1,7,-1,7),(-1,1,-1,1,-1,7))]
    print("PASS cubic descent,",sum(observed.values()),"outer elements,",checked,
          "possible spectra checked over a full period")
    print("PASS negative control, identical first and third traces, second traces 7 and 1")


def five():
    # The pair orbits over the Frobenius group and its dihedral subgroup.
    points = list(range(5))
    pairs = {frozenset([i,j]) for i in points for j in points if i!=j}
    def orbit(B,units):
        return {frozenset((a*x+b)%5 for x in B) for a,b in product(units,points)}
    full = [1,2,3,4]
    small = [1,4]
    for B in pairs:
        assert orbit(B,full)==pairs
        assert len(orbit(B,small))==5
        assert all(a in small for a,b in product(full,points)
                   if frozenset((a*x+b)%5 for x in B)==B)
    assert len({frozenset(orbit(B,small)) for B in pairs})==2
    print("PASS signed quintic, 10 pair weights in two quadratic orbits of five")


if __name__=="__main__":
    pairs()
    seven()
    five()
