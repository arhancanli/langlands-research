"""Arithmetic for the central double cover of S5, without character tables.

A pair (u,A) represents sqrt(2)^u A over F_25, u=0,1, A over F_5.
All determinant-one such matrices are included. The projective image is
PGL2(F_5); the even half is SL2(F_5). We compute representations on the
even subgroup by root lists in Q(zeta_60) and odd candidates in Q(zeta_24).
"""
from collections import Counter
from itertools import product

if not __debug__:
    raise RuntimeError("Assertions are required")


def mul(g,h):
    u,a,b,c,d = g
    v,x,y,z,w = h
    q = 2 if u and v else 1
    return (u^v, q*(a*x+b*z)%5, q*(a*y+b*w)%5,
            q*(c*x+d*z)%5, q*(c*y+d*w)%5)


def inv(g):
    u,a,b,c,d = g
    return (u,d,-b%5,-c%5,a)


I = (0,1,0,0,1)
Z = (0,4,0,0,4)
P = [g for g in product(range(2),range(5),range(5),range(5),range(5))
     if (g[0]+1)*(g[1]*g[4]-g[2]*g[3])%5==1]
G = [g for g in P if not g[0]]
assert len(P)==240 and len(G)==120
assert all(mul(inv(g),g)==I for g in P) and {mul(g,h) for g,h in product(P,repeat=2)}==set(P)


def power(g,n):
    y=I
    for _ in range(n):
        y=mul(y,g)
    return y


def order(g):
    return next(j for j in range(1,13) if power(g,j)==I)


def projorder(g):
    return next(j for j in range(1,7) if power(g,j) in {I,Z})


def conj(g,x):
    return mul(mul(inv(x),g),x)


def spectrum(n,*terms):
    return tuple(sorted(a%n for a in terms))


def reduce_trace(exps,n):
    # Exact quotient rings. Each key records lower powers in Phi_n.
    m,phi = {60:(16,{14:1,10:-1,8:-1,6:-1,2:1,0:1}),
             24:(8,{4:-1,0:1})}[n]
    z=[0]*n
    for j in exps:
        z[j%n]+=1
    for i in range(n-1,m-1,-1):
        for k,c in phi.items():
            z[i-m+k]-=z[i]*c
    return tuple(z[:m])


def scalar_trace(exps,n):
    t=reduce_trace(exps,n)
    assert not any(t[1:])
    return t[0]


def norm_sq(exps,n=24):
    return scalar_trace([x-y for x in exps for y in exps],n)


u5=(0,1,1,0,1)
c5={conj(u5,x) for x in G}
assert len(c5)==12


def planes(g):
    j=order(g)
    if j in (5,10):
        h=g if j==5 else mul(g,Z)
        x=12 if h in c5 else 24
        y=36-x
        if j==10:
            x+=30
            y+=30
    else:
        x=y=60//j
    return spectrum(60,x,-x),spectrum(60,y,-y)


def tensor(a,b):
    return spectrum(60,*(x+y for x,y in product(a,b)))


def sym(a,k):
    x,y=a
    return spectrum(60,*(j*x+(k-j)*y for j in range(k+1)))


def exterior(a,n):
    return spectrum(n,*(y+x for j,x in enumerate(a) for y in a[:j]))


def even_rows(g):
    a,b=planes(g)
    assert sym(a,3)==sym(b,3) and sym(a,4)==sym(b,4)
    assert sym(a,5)==tensor(a,sym(b,2))==tensor(b,sym(a,2))
    assert exterior(sym(a,3),60)==spectrum(60,0,*sym(a,4))
    return [(0,),sym(a,2),sym(b,2),tensor(a,b),sym(a,4),
            a,b,sym(a,3),sym(a,5)]


rows = {g:even_rows(g) for g in G}
degrees = list(map(len,rows[I]))
assert degrees == [1,3,3,4,5,2,2,4,6]
assert sum(d*d for d in degrees)==120
for j,k in product(range(9),repeat=2):
    t=reduce_trace((a-b for v in rows.values() for a in v[j] for b in v[k]),60)
    assert t==(120*int(j==k),)+(0,)*15
for g in G:
    for v in rows[g]:
        assert sum(v)%60==0
    for j in range(1,13):
        assert [spectrum(60,*(j*x for x in v)) for v in rows[g]]==rows[power(g,j)]
o=(1,1,0,0,3)
assert order(o)==8
for g in G:
    assert rows[conj(g,o)]==[rows[g][i] for i in [0,2,1,3,4,6,5,7,8]]
print("PASS 240 matrices, 120 even, 81 character inner products, all even powers and outer action")

# A character of the order-40 lift of the 5-normalizer. Its restriction
# to the central involution is -1. The two odd orbits are interchanged
# by the lifted sign. Compute induced traces by fixed cosets.
weight={mul(power(u5,j),power(o,k)):k for j,k in product(range(5),range(8))}
assert len(weight)==40 and weight[Z]==4
assert all((weight[x]+weight[y])%8==weight[mul(x,y)] for x in weight for y in weight)
reps=[]
unseen=set(P)
while unseen:
    x=min(unseen)
    reps.append(x)
    unseen.difference_update(mul(x,h) for h in weight)
assert len(reps)==6
def induced(g):
    return [3*weight[h] for x in reps if (h:=conj(g,x)) in weight]
for g in G:
    assert scalar_trace(induced(g),24)==scalar_trace(rows[g][-1],60)
assert sum(norm_sq(induced(g)) for g in P)==240
assert sum(norm_sq(induced(g))*((-1)**g[0]) for g in P)==0
print("PASS both extensions of the spin six by induction from the order-40 subgroup")

def lifts(sq):
    # All square roots of the prescribed unitary semisimple list.
    parts=[]
    for a,c in sorted(Counter(sq).items()):
        assert a%2==0
        parts.append([(a//2,)*j+(a//2+12,)*(c-j) for j in range(c+1)])
    return {spectrum(24,*(i for u in t for i in u)) for t in product(*parts)}


def neg(s):
    return spectrum(24,*(i+12 for i in s))


def even24(g,j):
    v=rows[g][j]
    assert all((a*24)%60==0 for a in v)
    return spectrum(24,*(a*24//60 for a in v))


def five(j):
    # Character W=Sym^2(standard)-1-standard. Verify from the powers
    # of an actual five-letter permutation in check_s5.py separately.
    return {2:(0,0,0,12,12),4:(0,6,12,12,18),6:(0,4,8,16,20)}[j]


def powered(s,j):
    return spectrum(24,*(x*j for x in s))

stats=Counter()
for g in P:
    if not g[0]: continue
    j=projorder(g)
    assert order(g)==2*j
    h=power(g,2)
    W=five(j)
    assert powered(W,2)==even24(h,4)
    ext=spectrum(24,0,*W)
    four=lifts(even24(h,7))
    X={v for v in four if exterior(v,24)==ext}
    assert len(X)==1+(j==6) and all(neg(v) in X for v in X)
    if j==2:
        assert not any(exterior(v,24)==neg(ext) for v in four)
    assert {norm_sq(v) for v in X}==({3} if j==6 else {0})
    six=lifts(even24(h,8))
    target={v for v in six if all(reduce_trace(powered(v,k),24)==reduce_trace(induced(power(g,k)),24)
                                    for k in range(1,13))}
    assert len(target)==1
    y=next(iter(target))
    assert sum(y)%24==0 and norm_sq(y)==(2 if j==4 else 0)
    candidates=set()
    for v in six:
        costs=[norm_sq(powered(v,k))-norm_sq(powered(y,k)) for k in range(1,13)]
        assert min(costs)>=0
        if not any(costs):
            if j==2:
                assert sum(v)%24==0
            if sum(v)%24==0:
                candidates.add(v)
    assert candidates=={y,neg(y)}
    if j==4:
        assert len(candidates)==2
    else:
        assert len(candidates)==1
    stats[j,len(four),len(X),len(six),len(candidates)]+=1
assert sum(stats.values())==120
print("order, four lifts, four survivors, six lifts, six survivors, number of odd elements")
for r,n in sorted(stats.items()):
    print("PASS",*r,n)
print("PASS unique exterior sign at transpositions and nonnegative endomorphism cost at all powers")


# Recover the five-letter quotient directly from commuting involutions.
def canonical(g):
    return min(g,mul(g,Z))

idp=canonical(I)
two={canonical(g) for g in G if projorder(g)==2}
assert len(two)==15
fours={frozenset([idp,x,y,canonical(mul(x,y))]) for x,y in product(two,repeat=2)
       if x!=y and canonical(mul(x,y)) in two}
assert len(fours)==5 and set.union(*(set(t) for t in fours))==two|{idp}
fivepoints=sorted(tuple(sorted(t)) for t in fours)
def perm(g):
    return tuple(fivepoints.index(tuple(sorted(canonical(conj(x,inv(g))) for x in t)))
                 for t in fivepoints)
act={g:perm(g) for g in P}
assert len(set(act.values()))==120 and len({act[g] for g in G})==60
assert {g for g in P if act[g]==tuple(range(5))}=={I,Z}
assert all(act[mul(g,h)]==tuple(act[g][i] for i in act[h]) for g,h in product(P,repeat=2))
def standard(g):
    return sum(i==x for i,x in enumerate(act[g]))-1

def square_traces(f,g):
    t,u=f(g)**2,f(mul(g,g))
    assert (t-u)%2==0
    return (t-u)//2,(t+u)//2

def Wtrace(g):
    return square_traces(standard,g)[1]-1-standard(g)

def check_rows(g):
    e=(-1)**g[0]
    V=standard(g)
    U=square_traces(standard,g)[0]
    W=Wtrace(g)
    Z2=scalar_trace(induced(mul(g,g)),24)
    Ysq=scalar_trace([x+y for x in induced(g) for y in induced(g)],24)
    assert Ysq==norm_sq(induced(g))
    assert square_traces(Wtrace,g)==(V*e+U,1+V+W+W*e)
    assert Ysq-Z2==2*(1+V+W+W*e) and Ysq+Z2==2*(V*e+W*e+2*U)
    assert len(induced(g))==1+W*e
    if g in rows:
        assert scalar_trace(rows[g][3],60)==V
        assert scalar_trace(rows[g][4],60)==W
    else:
        assert all(Wtrace(power(g,k))==scalar_trace(powered(five(projorder(g)),k),24)
                   for k in range(1,13))
    return 1,e,V,V*e,W,W*e,U

ordinary=[check_rows(g) for g in P]
for i,j in product(range(7),repeat=2):
    assert sum(row[i]*row[j] for row in ordinary)==len(P)*(i==j)
print("PASS five Sylow-2 subgroups, quotient map on 57600 products, 49 ordinary inner products")
print("PASS every exterior and symmetric square identity for W and Y and every odd power of W")
for j,d in [(6,4),(4,6)]:
    g=next(x for x in P if x[0] and projorder(x)==j)
    if d==4:
        v=next(v for v in lifts(even24(power(g,2),7))
               if exterior(v,24)==spectrum(24,0,*five(j)))
    else:
        v=next(v for v in lifts(even24(power(g,2),8))
               if all(reduce_trace(powered(v,k),24)==reduce_trace(induced(power(g,k)),24)
                      for k in range(1,13)))
    from math import gcd
    for k in range(1,25):
        assert (powered(v,k)!=powered(neg(v),k))==(gcd(k,j)==1)
        assert (norm_sq(powered(v,k))>0 or k%2==0)==(gcd(k,j)==1 or k%2==0)
print("PASS sharp coprimality tests on the two remaining pairs of spectra")
