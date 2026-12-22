"""Finite controls for the proof using repelling directions.

The geometry of specialization is not simulated. These checks address
the monomial resolution, chart dimensions and two polynomial steps.
"""
from fractions import Fraction
from itertools import combinations, product
from math import gcd
from pathlib import Path
from runpy import run_path

E = run_path(str(Path(__file__).with_name("check_excess.py")))
matrices, rank = E["matrices"], E["rk"]


def need(test, *context):
    if not test:
        raise ValueError(context)


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def fan(pairs):
    slopes = [(a-c,b-d) for (a,b),(c,d) in combinations(pairs,2)]
    rays = [(1,0)]
    pending = [(0,1)]
    while pending:
        v,w = rays[-1],pending.pop()
        need(v[0]*w[1]-w[0]*v[1] == 1,v,w)
        if any(dot(r,v)*dot(r,w)<0 for r in slopes):
            pending.extend((w,(v[0]+w[0],v[1]+w[1])))
        else:
            rays.append(w)
    for v,w in zip(rays,rays[1:]):
        ordered = sorted((dot(r,v),dot(r,w)) for r in pairs)
        need(all(a[0]<=b[0] and a[1]<=b[1] and a!=b
                 for a,b in zip(ordered,ordered[1:])),v,w)
    present = set(rays)
    for u,v in slopes:
        if u*v < 0:
            g = gcd(u,v)
            need((abs(v)//g,abs(u)//g) in present, u,v)
    return len(rays)-2


def check_fans():
    family = list(combinations(list(product(range(4),repeat=2)),4))
    family += [[(i*i, (n-i)**3) for i in range(n+1)] for n in range(3,13)]
    stats = [fan(s) for s in family]
    print("Toric fans",len(stats),"corner blowups",sum(stats),"max for one fan",max(stats))


def h0(i,g):
    return g if i==1 else (2*i-1)*(g-1)


def balance():
    for name,p in [("C3",2),("D4",2),("G2",2),("F4",3),("E6",3),("E8",5)]:
        n,blocks = matrices(name)
        h = len(n)+1
        j = p+1
        lost = {i:len(m)-rank(m,p) for i,m in enumerate(blocks,2)}
        need([i for i,x in lost.items() if x] == [j] and
             lost[j] == 1 and h == j*p and n[j-2]==n[j-1],name)
        n = [n[0]]+n+[0]  # semisimple rank at zero
        for g in range(2,65):
            for center in (0,1,5):
                n[0] = n[1]+center
                full = sum((n[i-1]-n[i])*h0(i,g) for i in range(1,h+1))
                need(full == (n[0]+2*sum(n[1:]))*(g-1)+center, name,g)
                new = 0
                for i in range(1,h+1):
                    d = h0(i,g)*(n[i-1]-n[i]+lost.get(i,0))
                    if i==h:
                        d -= h0(j,g)
                    need(d>=0,name,i,d)
                    new += d
                need(full==new,name,g,center)
        print(name,"p",p,"indices",(j,h),"ranks moved for g=2",h0(j,2),
              "top variables retained",h0(h,2)-h0(j,2))
    for name,p in [("G2",3)]+[("B"+str(i),2) for i in range(2,15)]:
        _,blocks = matrices(name)
        need(all(len(m)==rank(m,p) for m in blocks),name)
    print("Balance confirmed in genera 2 through 64 and three centre dimensions")


def perturb():
    # The top equation is read modulo the complementary summand.
    # In the special fibre the new j-variable vanishes and Frobenius
    # in the missing group coordinate is injective.
    total = 0
    for p in (2,3,5):
        for a,b,c,d in product(range(p), repeat=4):
            for s,t in product(range(p),repeat=2):
                z = ((a*s+b*t)**p % p,(c*s+d*t)**p % p)
                if (a*d-b*c)%p:
                    need((z==(0,0)) == (s==0 and t==0))
                    total += 1
        # For a polynomial with coefficients of absolute sum at most
        # three in each row, r=4 suffices on the geometric generic fibre.
        for x,y in product(range(-20,21),repeat=2):
            z = 2*x**p - y**p, x**(p-1)*y + 2*y**p
            v = max(abs(x),abs(y))
            need(max(map(abs,z))<=3*v**p)
            need((z==(4*x**p,4*y**p)) == (v==0))
    print("Two-coordinate injectivity tests",total,"and 5043 integral test inputs")


def arcs():
    total=0
    for w in [(1,-2,3,0),(6,12,-11,0),(4,12,-3,5),(6,30,-29,3)]:
        for v in product(range(1,9),repeat=len(w)):
            a = min(Fraction(b,h) for b,h in zip(v,w) if h>0)
            res = [b-a*h for b,h in zip(v,w)]
            need(min(res)==0 and all(h>0 for h,d in zip(w,res) if d==0),w,v)
            total+=1
    print("Arc normalizations",total)


if __name__=="__main__":
    check_fans()
    balance()
    perturb()
    arcs()
