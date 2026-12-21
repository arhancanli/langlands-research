"""Signs in the projective central block. Exact arithmetic in Q(zeta_60)."""
from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
from itertools import product
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Assertions are required")
with redirect_stdout(StringIO()):
    tab=run_path(str(Path(__file__).with_name("check_spin.py")))
G,I,Z,rows,mul,inv,power,conj,order,reduce_trace=(
    tab[k] for k in "G I Z rows mul inv power conj order reduce_trace".split())
sp=list(range(5,9))
ordinary=list(range(5))
D=[len(v) for v in rows[I]]
assert sum(D[i]**2 for i in sp)==sum(D[i]**2 for i in ordinary)==60

irregular={g for g in G if mul(g,Z) in {conj(g,t) for t in G}}
assert len(irregular)==30 and irregular=={g for g in G if order(g)==4}
outside={g for g in G if any(reduce_trace(rows[g][i],60)!=(0,)*16 for i in sp)}
assert set(G)-outside==irregular
print("PASS 90 supported matrices, 30 killed by a central commutator")

def inf_sum(w,g):
    return reduce_trace((w[t] for x in G if (t:=conj(g,x)) in w),60)

zchar={I:0,Z:30}
central={g:inf_sum(zchar,g) for g in G}
checks=0
bad=0
for r in G:
    if order(r) not in (4,6,10):
        continue
    n=order(r)
    for v in range(1,n,2):
        w={power(r,j):v*(60//n)*j%60 for j in range(n)}
        assert w[Z]==30
        same=all(inf_sum(w,g)==central[g] for g in G)
        assert same==(n==4)
        if same:
            checks+=1
            for i in sp:
                assert 2*rows[r][i].count(v*(60//n))==D[i]
        else:
            bad+=1
print("PASS",checks,"order-four generators with either line giving the square root")
print("PASS",bad,"choices at orders six and ten fail the equality as required")

def ok_spin(a):
    x,y,z,w=a
    return min(w,z+w,x+z+w,y+z+w,x+y+w)>=0

def ok_ord(a):
    t,b,c,d,e=a
    return min(t,e,t+d,b+c,b+d+e,c+d+e,b+c+d)>=0

def sign_cost(a,n):
    return sum(x*x for x in a)<=n*n

def check_cyclic(a,part):
    for r in reps:
        n=order(r)
        # All eigenvalue multiplicities in the restricted virtual character.
        freq=Counter()
        for i,t in zip(part,a):
            for v in rows[r][i]:
                freq[v]+=t
        if any(v<0 for v in freq.values()):
            return False
    return True

seen=set()
reps=[]
for g in G:
    if g in seen:
        continue
    seen.update(conj(g,x) for x in G)
    reps.append(g)
assert len(reps)==9
totals=Counter()
defect=0
for part,test,density in [(sp,ok_spin,45),(ordinary,ok_ord,60)]:
    for a in product(range(-4,5),repeat=len(part)):
        if not test(a):
            continue
        assert check_cyclic(a,part)
        n=sum(D[i]*k for i,k in zip(part,a))
        assert n>=0 and (n!=0 or not any(a))
        assert 60*sum(k*k for k in a)<=density*n*n
        for i,k in zip(part,a):
            assert (60*k-D[i]*n)**2<=(60-D[i]**2)*(density-1)*n*n
            assert n==0 or D[i]==1 or abs(k)<n
            defect+=1
        if part==sp:
            x,y,z,w=a
            assert n==2*(x+y+2*z+3*w) and n>=4*max(-x,-y,0) and n>=-2*z
            assert n*3>=4*sum(max(0,-k) for k in (x,y,z))
            if x<0 and n==-4*x:
                assert z==y==-x-w and 0<=w<=-2*x
                totals["minimal plane"]+=1
            if z<0 and n==-2*z:
                assert x==y==0 and w==-z
                totals["minimal spin four"]+=1
        else:
            t,b,c,d,e=a
            assert n>=4*max(-b,-c,0) and 2*n>=-5*d
            if d<0 and n==(-5*d+1)//2:
                assert t==-d and b==c==(-d+1)//2 and e==(-d)//2
                totals["minimal ordinary four"]+=1
        totals["spin" if part==sp else "ordinary"]+=1

print("PASS",dict(sorted(totals.items())),defect,"dimension-sensitive inequalities")
examples=0
for k in range(1,121):
    for w in range(2*k+1):
        examples+=1
        a=(-k,k-w,k-w,w)
        assert ok_spin(a)
        assert sum(D[i]*v for i,v in zip(sp,a))==4*k
    assert ok_spin((0,0,-k,k))
    assert ok_ord((k,(k+1)//2,(k+1)//2,-k,k//2))
print("PASS 120 pole sizes and",examples,"equality vectors for the plane order")
