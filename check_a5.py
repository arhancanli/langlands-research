"""Exact character identities and a check of the Doud-Moore polynomial.
Run with python3 -I. No numerical L-values are used.
"""
from itertools import permutations, product
from fractions import Fraction as F
from math import prod
from collections import Counter

if not __debug__:
    raise RuntimeError("Run without -O")

I = tuple(range(5))
def mul(x,y):
    return tuple(x[i] for i in y)
def inv(x):
    return tuple(x.index(i) for i in I)
def conj(x,y):
    return mul(inv(x),mul(y,x))
def even(x):
    return sum(x[i] > x[j] for i in I for j in range(i+1,5)) % 2 == 0

G = [x for x in permutations(I) if even(x)]
r = (1,2,3,4,0)
powers = [I]
for _ in range(4):
    powers.append(mul(r,powers[-1]))
D = [x for x in G if conj(x,r) in powers]
A = [x for x in G if x[4]==4]
S = [x for x in G if set(x[:2])=={0,1}]
assert (len(G),len(D),len(A),len(S)) == (60,10,12,6)
first = {conj(x,r) for x in G}
def col(g):
    if g==I: return 0
    if mul(g,g)==I: return 1
    if mul(mul(g,g),g)==I: return 2
    return 3 if g in first else 4

assert Counter(map(col,G)) == {0:1,1:15,2:20,3:12,4:12}

# Q[z]/(1+z+z^2+z^3+z^4), represented by four rational coordinates.
def coeff(pairs):
    v = [0]*5
    for i,m in pairs: v[i%5] += m
    return tuple(u-v[-1] for u in v[:4])
def scalar(n):
    return coeff([(0,n)])
def add(*vs):
    return tuple(map(sum,zip(*vs)))
def times(n,v):
    return tuple(n*a for a in v)
def multiply(u,v):
    return coeff((i+j,x*y) for i,x in enumerate(u) for j,y in enumerate(v))
def row(*vs):
    return tuple(v if isinstance(v,tuple) else scalar(v) for v in vs)
alpha = coeff([(0,1),(1,1),(-1,1)])
beta = coeff([(0,1),(2,1),(-2,1)])
table = [row(1,1,1,1,1),row(3,-1,0,alpha,beta),row(3,-1,0,beta,alpha),
         row(4,0,1,-1,-1),row(5,1,-1,0,0)]
for i,j in product(range(5),repeat=2):
    assert add(*(multiply(table[i][col(g)],table[j][col(g)]) for g in G))==scalar(60*(i==j))
def induced(H,f,g):
    return times(F(1,len(H)),add(times(0,f(I)),*(f(h) for x in G if (h:=conj(x,g)) in H)))

# The degree-five irreducible is the complement to constants in the
# permutation action on the six order-five subgroups. Separately verify
# its induction from a nontrivial A4 / V4 character using rational pairs.
V4 = [g for g in A if col(g) in (0,1)]
a = next(g for g in A if g not in V4)
coset = {mul(a,g) for g in V4}
def cube(g):
    return (1,0) if g in V4 else (0,1) if g in coset else (-1,-1)
for g in G:
    t,b,c,d,e = [v[col(g)] for v in table]
    one = lambda _: scalar(1)
    assert induced(A,one,g)==add(t,d)
    assert induced(D,one,g)==add(t,e)
    assert induced(A,cube,g)==(e[0],0)
    assert induced(D,lambda h:scalar(1 if h in powers else -1),g)==add(b,c)
    assert induced(S,lambda h:scalar(1 if h[0]==0 else -1),g)==add(b,c,d)
    for j,v in [(1,b),(2,c)]:
        assert induced(powers,lambda h:coeff([(j*powers.index(h),1)]),g)==add(v,d,e)
print("PASS all 60 elements, seven monomial rows, both degree-12 characters")

# Exact Sylvester resultant for the monic quintic and derivative.
p = [1,-1,-780,-1795,3106,344]
dp = [(5-i)*n for i,n in enumerate(p[:-1])]
M = [[F(0)]*i + list(map(F,v)) + [F(0)]*(9-i-len(v))
     for v in (p,dp) for i in range(10-len(v))]
for i in range(9):
    assert M[i][i]
    for j in range(i+1,9):
        z=M[j][i]/M[i][i]
        M[j]=[x-z*y for x,y in zip(M[j],M[i])]
disc=prod(M[i][i] for i in range(9))
print("polynomial discriminant",disc,"index squared relative to field discriminant 1951^4",disc/1951**4)
def evaluate(x):
    return sum(n*x**(5-i) for i,n in enumerate(p))
intervals=[(i,i+1) for i in range(-100,100) if evaluate(i)*evaluate(i+1)<0]
assert len(intervals)==5
print("PASS five real roots",intervals)

# Independent signed order check, including failures of overstrong claims.
count=0
for t,b,c,d,e in product(range(-5,6),repeat=5):
    U,R,P,W,S=t+d,b+c,b+d+e,c+d+e,b+c+d
    if min(t,e,U,R,P,W,S)<0 or b>=0: continue
    count+=1
    k=-b
    T=t+3*b+3*c+4*d+5*e
    assert W==P+R+2*k and U+e>=k and T>=4*k
    assert (T==4*k)==((t,c,d,e)==(0,k,k,0))
assert count
print("PASS",count,"admissible pole vectors in [-5,5]^5")

# Degree 5 irreducibility and a three-cycle at primes of good reduction.
# Ascending coefficient order. A reducible quintic with no linear factor
# must have a monic quadratic factor.
assert disc == 1951**4 * 136178**2
def divrem(f,g,l):
    h = [u%l for u in f]
    for j in reversed(range(len(f)-len(g)+1)):
        c = h[j+len(g)-1]
        for k,m in enumerate(g):
            h[j+k]=(h[j+k]-c*m)%l
    return h[:len(g)-1]
cert = {}
for l in range(2,200):
    if any(l%i==0 for i in range(2,l)) or disc%l==0: continue
    roots = [i for i in range(l) if evaluate(i)%l==0]
    if len(roots)==2:
        cert.setdefault("3+1+1",(l,roots))
    if not roots and not any(divrem(p[::-1],(a,b,1),l)==[0,0]
                              for a,b in product(range(l),repeat=2)):
        cert.setdefault("5",(l,roots))
    if len(cert)==2: break
assert len(cert)==2
print("PASS good reduction witnesses",cert)
