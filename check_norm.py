"""Exact checks of the induction, conductor bookkeeping and two lengths."""
from collections import Counter
from contextlib import redirect_stdout
from fractions import Fraction as F
from itertools import product, combinations
from io import StringIO
from math import gcd
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

with redirect_stdout(StringIO()):
    dct=run_path(str(Path(__file__).with_name("check_spin.py")))
G,I,Z,rows,mul,inv,power,conj,order,reduce_trace=(
    dct[k] for k in "G I Z rows mul inv power conj order reduce_trace".split())

def check_ind(weights,target):
    assert weights[Z]==30
    assert all((weights[x]+weights[y])%60==weights[mul(x,y)]
               for x,y in product(weights,repeat=2))
    reps=[]
    rest=set(G)
    while rest:
        r=min(rest)
        reps.append(r)
        rest.difference_update(mul(r,x) for x in weights)
    for g in G:
        induced=[weights[v] for r in reps if (v:=conj(g,r)) in weights]
        assert reduce_trace(induced,60)==reduce_trace(
            (e for i in target for e in rows[g][i]),60)

# Two extensions of the trivial character on the rotations.
for n,target in [(5,[8]),(3,[7,8])]:
    r=next(g for g in G if order(g)==n)
    s=next(g for g in G if order(g)==4 and conj(r,g)==inv(r))
    for a in [15,45]:
        weights={mul(power(r,j),power(s,k)):a*k%60
                 for j,k in product(range(n),range(4))}
        assert len(weights)==4*n
        check_ind(weights,target)
    if n==5:
        for t in [5,6]:
            for a in rows[r][t]:
                weights={mul(power(r,j),power(Z,k)):(a*j+30*k)%60
                         for j,k in product(range(n),range(2))}
                check_ind(weights,[t,7,8])
    else:
        # The cyclic six subgroup inside the binary group is not used here.
        assert len(weights)==12
print("PASS 8 spin inductions on all 120 matrices, including both choices on each generator")

for g in G:
    t,b,c,D,e,X,Y,S,W=rows[g]
    assert dct["tensor"](X,D)==tuple(sorted(Y+W))
    assert dct["tensor"](Y,D)==tuple(sorted(X+W))
    assert dct["tensor"](X,t+D)==tuple(sorted(X+Y+W))
print("PASS both tensor identities and the tetrahedral row on all 120 matrices")

# Bounds for the conductor times the missing Euler factors.
pairs=missing=lower=0
for p,e in [(3,4),(5,3),(7,2),(11,2)]:
    q=p**e
    tot=q-q//p
    g=next(j for j in range(2,q) if gcd(j,q)==1 and
           len({pow(j,i,q) for i in range(tot)})==tot)
    # Character j evaluates on the generator as exp(2*pi*i*j/tot).
    cond=[]
    for j in range(tot):
        a=next(r for r in range(e+1)
               if all(i*j%tot==0 for i in range(tot) if pow(g,i,p**r)==(1%p**r)))
        cond.append(a)
    for j,k in product(range(tot),repeat=2):
        a,b,c=cond[j],cond[k],cond[(j-k)%tot]
        m=int(c==0 and max(a,b)>0)
        assert c<=max(a,b) and c+m<=a+b
        assert not m or a==b>0
        if c<max(a,b) and c>0: lower+=1
        pairs+=1
        missing+=m
print("PASS",pairs,"local conductor pairs,",missing,"missing factors,",lower,"partial drops")

def B(l,x):
    if l<3:
        return max(F(l),x)
    return max(F(1),x,1+F(1,l)*(2*x-1),x+F(1,l)*(2-x))

def exponent(l,h,d,x,y):
    return max(B(l,x)-d*x,B(l,y)-d*y,(B(l,x)+B(l,h)-d*y)/2)

def det(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])
            +a[2]*(b[0]*c[1]-b[1]*c[0]))

def optimize(l,h,d):
    # Coefficients a,b,c,t of the inequalities a*x+b*y+c*rate >= t.
    constraints=[(1,0,0,0),(-1,1,0,0)]
    terms=[(0,1),(1,0),(F(2,l),1-F(1,l)),(1-F(1,l),F(2,l))]
    for u,v in terms:
        constraints.extend([(d-u,0,1,v),(0,d-u,1,v),(-u,d,2,v+B(l,h))])
    feasible=[]
    for planes in combinations(constraints,3):
        a,b,c,t=zip(*planes)
        D=det(a,b,c)
        if D:
            x,y,R=F(det(t,b,c),D),F(det(a,t,c),D),F(det(a,b,t),D)
            if all(A*x+B1*y+C*R>=T for A,B1,C,T in constraints):
                assert 0<=x<=y and R==exponent(l,h,d,x,y)
                feasible.append((R,x,y))
    return min(feasible)

count=0
for m,j in product(range(1,33),range(1,30)):
    h,d=F(m,2),F(j,30)
    for l in [1,2]:
        y=(l+B(l,h))/(2-d)
        assert l<=y
        R=exponent(l,h,d,F(l),y)
        assert R==y*(1-d)
        assert (R<l)==(h*(1-d)<l)
    for l in [3,4,5,6,12,100]:
        R=exponent(l,h,d,F(1,2),h)
        assert (R<1)==(h*d>B(l,h)-1)
        for k in range(5):
            x=F(1,2)+F(k,4)*(h-F(1,2))
            assert B(l,x)-d*x<=R
            count+=1
print("PASS",count,"interior and endpoint checks plus both full-slope thresholds")

for l,m,a in [(6,2,F(7,12)),(6,2,F(3,5)),(6,2,F(2,3)),(6,2,F(3,4)),
              (6,2,F(4,5)),(6,2,F(5,6)),(6,2,F(9,10)),(6,5,F(5,6)),
              (6,6,F(9,10)),(6,10,F(11,12)),(3,2,F(3,4)),(4,2,F(3,4))]:
    h,d=F(m,2),2*a-1
    R,x,y=optimize(l,h,d)
    assert R<=exponent(l,h,d,F(1,2),h)
    print("PASS l m a x y R",l,m,a,x,y,R)


def powered(l,h,d,s):
    T=max(2*s,h)
    return max(B(l,s)-d*s,B(l,T)-d*T)

cases=0
for l,h,d,s in [(6,F(1),F(2,3),F(3,4)),(6,F(5,2),F(2,3),F(5,4)),
                (6,F(5),F(5,6),F(2))]+[
                    (l,F(m,2),d,F(l)/(2-d) if l in (1,2) else F(2))
                    for m,l,d in product([1,2,3,4,5,6,8,10,18],[1,2,3,4,6,12],
                                         [F(1,8),F(1,3),F(2,3),F(5,6),F(21,22)])]:
    T=max(2*s,h)
    for j in range(1,65):
        r=j*T/64
        k=-(-s//r)
        assert 1<=k<=64 and s<=r*k<=T
        assert B(l,k*r)-d*k*r<=powered(l,h,d,s)
        cases+=1
    if l in [1,2]:
        assert powered(l,h,d,s)==max(2*l/(2-d),h)*(1-d)
    if h>=4:
        assert powered(l,h,d,s)==h*(1-d)
assert powered(6,F(1),F(2,3),F(3,4))==F(7,12)<F(25,42)
print("PASS",cases,"power choices and convex costs, including the strict 7/12 improvement")
