"""Independent rational optimization and finite-field controls for density.tex.
Uses only Python's standard library. Run with -I and assertions enabled."""
from fractions import Fraction as Q
from collections import Counter
from itertools import combinations, product
from math import gcd

one=Q(1)
c5=Q(5,6)
def rate(d,t): return 1-2*d*t/3
def short(d,a): return (15*a+3*a*d)/(15*a-2*d*d)
def long(d): return 5/(5-2*d*d)

def upper(d,r,n,k,a):
    ec=1+c5*max(0,r-1)
    if k==0: return ec-d*(r+n)+n
    b=1 if k==2 else 1+a*max(0,k*n-Q(1,2))
    return (k*ec+b-k*d*(r+n))/(k+1)

# r<=1 uses only the fourth moment, with equality on r+n=t.
# For r>=1 all four costs increase with r when d<=5/6. Replacing
# r by t reduces the two-dimensional problem to n>=0.
# Take the actual lower envelope, independently of the analytic case split.
def maximum(d,t,a):
    keys=(0,2) if a==0 else (0,2,3,4)
    def f(k,n): return upper(d,t,n,k,a)
    cuts=(Q(0),Q(1,8),Q(1,6),Q(1))
    best=rate(d,t)
    points=0
    for l,h in zip(cuts,cuts[1:]):
        test={l,h}
        for i,j in combinations(keys,2):
            b,c=f(i,l)-f(j,l),f(i,h)-f(j,h)
            if b*c<0: test.add(l+(h-l)*b/(b-c))
        points+=len(test)
        for n in test:
            best=max(best,min(f(k,n) for k in keys))
    # n>=1 uses the decreasing fourth estimate.
    assert f(2,one)<=rate(d,t)
    return best,points

def verify():
    counts=Counter()
    for j in range(501):
        d=Q(j,600)
        ts=[(0,long(d))]
        if d<=Q(2,3): ts.extend((a,short(d,a)) for a in [1,2])
        for a,t in ts:
            x,pts=maximum(d,t,a)
            assert 1<=t<=Q(3,2) and x==rate(d,t)
            counts["envelopes"]+=1
            counts["checks"]+=pts
            if a:
                assert t>=1+d/5
                n=Q(1,6)+d*t/(9*a)
                assert upper(d,t,n,3,a)==x==upper(d,t,n,2,a)
                assert d==0 or x<rate(d,one)
            else:
                assert (2*x<1)==(6*d*d+20*d>15)
                n=d*t/3
                assert upper(d,t,n,0,a)==x==upper(d,t,n,2,a)
            # Perturb the length at the touching estimates. Extending
            # the inverse without paying its increased cost gives a false claim.
            if d:
                v=t+Q(1,1000)
                if a==0:
                    n=d*v/3
                    assert min(upper(d,v,n,k,a) for k in [0,2])>rate(d,v)
                else:
                    n=Q(1,6)+d*v/(9*a)
                    assert min(upper(d,v,n,k,a) for k in [2,3])>rate(d,v)
                counts["length controls"]+=1
    table=[(Q(3,4),Q(2,3),Q(17,27),Q(18,29)),
           (Q(4,5),Q(3,5),Q(57,107),Q(9,17)),
           (Q(5,6),Q(5,9),Q(17,37),Q(59,127)),
           (Q(13,15),Q(23,45),Q(333,883),None)]
    for a,v0,v1,v2 in table:
        d=2*a-1
        assert (v0,v1)==(rate(d,one),rate(d,long(d)))
        if v2: assert v2==rate(d,short(d,1))
        print("a",a,"old",v0,"long",v1,"short 1",v2)
    print(dict(counts))

def field(p):
    # Representation of F_(p^2) by pairs in F_p[X]/(X^2-b).
    b=next(t for t in range(2,p) if pow(t,(p-1)//2,p)==p-1)
    def mul(v,w):
        return (v[0]*w[0]+b*v[1]*w[1])%p,(v[0]*w[1]+v[1]*w[0])%p
    def power(v,n):
        z=(1,0)
        while n>0:
            if n%2: z=mul(z,v)
            v=mul(v,v); n//=2
        return z
    bad=badnorm=0
    for u in range(p):
        d=pow(u,(p-1)//6,p)
        actual=power((u,0),(p*p-1)//6)
        assert actual==(d*d%p,0)
        bad+=actual!=(d,0)
    for x,y in product(range(p),repeat=2):
        v=x,y
        nm=(x*x-b*y*y)%p
        assert power(v,p+1)==(nm,0)
        w=power(v,(p*p-1)//6)
        assert w==(pow(nm,(p-1)//6,p),0)
        badnorm+=w!=(pow((x*x+b*y*y)%p,(p-1)//6,p),0)
    assert bad==5*(p-1)//6 and badnorm>0
    return p,p*p,bad,badnorm

def pairs(limit):
    factors=[i for i in range(1,limit+1) if all(i%(k**6) for k in range(2,8) if k**6<=i)]
    def sixth_root(n):
        r=1
        while (r+1)**6<=n:r+=1
        return r
    direct=Counter()
    for i in range(1,limit+1):
        r=max(k for k in range(1,1+sixth_root(i)) if i%(k**6)==0)
        direct[i//r**6]+=1
    assert set(factors)==set(direct)
    assert sum(v*v for v in direct.values())==sum(sixth_root(limit//g)**2 for g in factors)
    return sum(v*v for v in direct.values())

if __name__=='__main__':
    if not __debug__:raise RuntimeError("enable assertions")
    verify()
    out=list(map(sum,zip(*(field(p) for p in (13,37,61,73,97,109)))))
    print("embedded, all pairs, rejected missing square, rejected wrong norm",*out)
    print("integer sixth-power matching pairs at 20000",pairs(20000))
    print("PASS")
