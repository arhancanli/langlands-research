"""Exact local enumeration for FIVE.md. Run with python3 -I.
The 5-dimensional representation W is sign times the nonconstant part
of the action on Sylow 5-subgroups. Trace calculations also use Sym^2 V.
"""
from itertools import permutations, combinations_with_replacement
from collections import Counter
if not __debug__:
    raise RuntimeError("Run without -O")

I = tuple(range(5))
G = list(permutations(I))
def prod(g,h):
    return tuple(g[h[i]] for i in I)
def inv(g):
    return tuple(g.index(i) for i in I)
def power(g,k):
    h=I
    for _ in range(k):
        h=prod(h,g)
    return h
def conjugate(g,h):
    return prod(prod(g,h),inv(g))
def types(g):
    pool=set(range(len(g)))
    lengths=[]
    while pool:
        i=min(pool)
        length=0
        while i in pool:
            pool.remove(i)
            i=g[i]
            length+=1
        lengths.append(length)
    return tuple(sorted(lengths,reverse=True))
def sign(g):
    return (-1)**(len(g)-len(types(g)))
def V(g):
    return sum(i==j for i,j in enumerate(g))-1
def W(g):
    x=V(g)
    assert (x*x+V(prod(g,g)))%2==0
    return (x*x+V(prod(g,g)))//2-1-x

S = list({frozenset(power(g,k) for k in range(5)) for g in G if types(g)==(5,)})
assert len(S)==6
def sylow_perm(g):
    return tuple(S.index(frozenset(conjugate(g,x) for x in group)) for group in S)
def trace12(e):
    # ζ^4=ζ²−1, ζ a primitive twelfth root. Reduce every trace to this basis.
    a=[0]*12
    for i in e:
        a[i%12]+=1
    for j in range(11,3,-1):
        a[j-2]+=a[j]
        a[j-4]-=a[j]
    assert a[1:4]==[0]*3
    return a[0]
def square(e):
    return tuple(sorted(2*i%12 for i in e))
def spectra(g):
    angles=[]
    for n in types(sylow_perm(g)):
        assert 12%n==0
        angles.extend(12*i//n for i in range(n))
    angles.remove(0)
    return tuple(sorted((6+i)%12 for i in angles))
def reciprocal(e):
    return tuple(sorted((-i)%12 for i in e))==e

# All possible lifts of the three squared spectra have orders dividing 12.
candidates = {}
for e in combinations_with_replacement(range(12),5):
    if sum(e)%12==0 and reciprocal(e):
        candidates.setdefault(square(e),[]).append(e)
rows = {}
counts = Counter()
for g in G:
    s=sylow_perm(g)
    assert W(g)==sign(g)*(sum(i==j for i,j in enumerate(s))-1)
    assert sign(g)**5*sign(s)==1
    if sign(g)==1:
        continue
    a=spectra(g)
    assert W(g)==trace12(a) and sum(a)%12==0
    r=W(g)
    assert a in candidates[square(a)]
    checks=[]
    for b in candidates[square(a)]:
        t=trace12(b)
        for j in range(1,13):
            y=trace12([j*i for i in b])
            z=trace12([j*i for i in a])
            assert z==W(power(g,j))
            cost=(2*y+(-1)**j)**2-(2*z+(-1)**j)**2
            assert cost>=0
            assert (cost==0)==(sorted(j*i%12 for i in b)==sorted(j*i%12 for i in a))
        checks.append((t,(2*t-1)**2-(2*r-1)**2))
    key=types(g)
    info=(r,tuple(sorted(checks)))
    assert rows.setdefault(key,info)==info
    counts[key]+=1
assert sum(counts.values())==60
assert sum(W(g)**2 for g in G)==120
assert sum(W(g)**2 for g in G if sign(g)==1)==60
for key in sorted(rows):
    print("PASS",key,counts[key],rows[key])
print("PASS 120 elements, W irreducible on S5 and A5, all determinant-one reciprocal lifts and all powers")
