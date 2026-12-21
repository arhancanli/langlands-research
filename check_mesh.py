"""Exact tests for vertical shifts and for the fixed-numerator construction."""
from collections import Counter
from fractions import Fraction as Q
from math import isqrt, lcm


def prime(n):
    return n >= 2 and all(n%d for d in range(2,isqrt(n)+1))


def root(p, a, r):
    q = p
    for _ in range(1,r):
        a += q*(-((a*a-2)//q)*pow(2*a,-1,p) % p)
        q *= p
    assert (a*a-2)%q == 0
    return a


def choose(p,a):
    # Use the least positive norm per requested class, ignoring multiples of p
    # and primes whose multiplicative group has order divisible by p.
    work = sorted((x*x-2*y*y,x,y) for x in range(2,150) for y in range(1,x)
                  if prime(x*x-2*y*y))
    taken, classes = {p}, {}
    for q,x,y in work:
        u = (x+a*y)%p
        if u == 0 or q in taken or q%p==1 or len(classes.get(u,()))>=2:
            continue
        classes.setdefault(u,[]).append((x,y,q))
        taken.add(q)
    assert set(classes)==set(range(1,p)) and all(len(R)==2 for R in classes.values())
    h = lcm(p-1,*(q-1 for q in taken))
    for R in classes.values():
        for x,y,q in R:
            t = -x*pow(y,-1,q)%q
            assert (t*t-2)%q==0 and pow(3+2*t,h,q)==1
    assert h%p
    return h,classes


def vanish(c,p,P):
    # Divisibility by the prime-power cyclotomic polynomial, using the
    # representative of degree below P.
    return all(c[i]==c[i%(P//p)] for i in range(P))


def test_prime(p,H,E,r,controls=True):
    # The Fourier array is stored by output residue. Distinct residues give
    # independent formal vectors, not just independent numerical phases.
    P = p**H
    M = P*p**r
    assert (E-1)%p**r==0 and (E-1)%p**(r+1)
    A = [(pow(E,x,M)-1)//p**r for x in range(P)]
    assert len(set(A))==P
    units = [u for u in range(P) if u%p]
    def block(u,k=1,l=1):
        B = [[0]*P for _ in range(P)]
        for x,b in enumerate(A):
            for y,d in enumerate(A):
                B[(u*(b-d))%P][(x*k-y*l)%P]+=1
        return B
    # Accumulate the diagonal as a polynomial before substituting each k.
    tall = [[0]*P for _ in range(P)]
    reps = {}
    c = Counter()
    for u in units:
        D = block(u)
        u0 = u%(p**r)
        assert D==reps.setdefault(u0,D)
        c["cosets"] += 1
        for row,src in zip(tall,D):
            for i,v in enumerate(src):
                row[i]+=v
    ans = [0]*P
    ans[0] = P*len(units)
    for u in units:
        ans[u*(P//p)%P]-=P
    for k in range(P):
        for row,b in zip(tall,ans):
            v = [0]*P
            for i,m in enumerate(row):
                v[k*i%P]+=m
            v[0]-=b
            if k%p:
                assert vanish(v,p,P)
                c["coeffs"] += 1
            elif b<0:
                assert not vanish(v,p,P)
                c["imprimitive"] += 1
    if controls:
        assert block(1,1,-1)!=block(1)
        bad = block(1,1,-1)[0]
        good = block(1)[0]
        assert not vanish([a-b for a,b in zip(bad,good)],p,P)
        c["sign"]+=1
        if r<H:
            # Off-diagonal covariance instead of invariance
            k,l=1,1+p**r
            U=block(1,k,l)
            V=block(E%P,k,l)
            assert U!=V
            assert all(T[i]==S[(i+k-l)%P] for S,T in zip(U,V) for i in range(P))
            c["covariance"]+=1
    print("p=%d, H=%d, r=%d, independent coordinates=%d"%(p,H,r,c["coeffs"]))
    return c


def test_field(p,a):
    h,C=choose(p,a)
    H=2 if p==7 else 1
    P=p**H
    E=pow(3+2*root(p,a,H+1),h,P*p)
    assert E%p==1 and (E-1)%(p*p)
    print("Q(sqrt(2)), p=%d, exponent %s, %d prime generators"%(p,h,2*len(C)))
    c = test_prime(p,H,E,1)
    # Two generators for both signs with the same unit class. The sign is
    # folded into the local unit, independently of the archimedean phase.
    for u in range(1,p):
        for eta in [1,-1]:
            R = C[eta*u%p]
            assert R[0][2]!=R[1][2]
            (x,y,q),(X,Y,Q0)=R
            assert x*Y!=y*X
            for x,y,q in R:
                assert (eta*(x+y*a)-u)%p==0
                c["numerators"] += 1
    return c


def local_scalar():
    c=0
    for p in [3,5,7,17,23]:
        for x in [Q(1), Q(-1)]:
            for y in [Q(1), Q(-1)]:
                for i in range(1,p-1):
                    z=Q(i+1,p)
                    A=(1-x*z)*(1-y*z)
                    B=(1-p*x*z)*(1-p*y*z)
                    v=1-(1-Q(p,p-1)*A)/(p*x*y*z*z)
                    assert v==B/((p-1)*p*x*y*z*z) and v
                    c+=1
    return c


if __name__=="__main__":
    totals=Counter()
    for args in [(7,3),(17,6),(23,5)]:
        totals.update(test_field(*args))
    for p,H,r in [(3,1,1),(3,2,2),(3,3,1),(3,3,2),(3,4,1),(5,2,1),(5,3,2)]:
        totals.update(test_prime(p,H,1+2*p**r,r))
    totals["Euler"]=local_scalar()
    print(dict(totals))
    print("Exact finite controls passed")
