#!/usr/bin/env python3
"""Independent finite checks in Q(sqrt(5)) and in formal Euler variables.

The finite group and field computations use integers. The central-value
tests are floating point diagnostics, not interval enclosures or proofs.
"""
from collections import Counter
from itertools import product
from math import ceil, gamma, isqrt, log, pi, prod, sqrt
import mpmath as mp
import numpy as np
from scipy.integrate import quad
from scipy.special import k0

def roots(p):
    return [r for r in range(p) if (r*r-r-1)%p == 0]

def mul(x,y,p):
    a,b=x
    c,d=y
    return ((a*c+b*d)%p,(a*d+b*c+b*d)%p)

def unit_tag(prime, exponent, minus):
    p,r=prime
    if r is not None:
        return ((-1 if minus else 1)*pow(r,exponent,p))%p
    s=(p-1,0) if minus else (1,0)
    for _ in range(exponent):
        s=(s[1],(s[0]+s[1])%p)
    return s

def allblocks(ps):
    return [(p,r) for p in ps for r in (roots(p) or [None])]

def projections():
    # All primes here are unramified. None indicates an inert prime.
    blocks=allblocks([2,3,7,31,41])
    tail=[(11,4),(61,18)]
    primes=blocks+tail
    ts=range(2*240)
    tags=[tuple(unit_tag(prime,t%240,t>=240) for prime in primes) for t in ts]
    assert all(unit_tag(prime,240,False)==unit_tag(prime,0,False) for prime in primes)
    pivots=[i for i,(p,r) in enumerate(primes) if p in [7,31,41]]
    assert len({tuple(row[i] for i in pivots) for row in tags})==len(set(tags))
    def h(indices):
        H=len({tuple(row[i] for i in indices) for row in tags})
        phi=prod((primes[i][0]**(1+(primes[i][1] is None)))-1 for i in indices)
        assert phi%H==0
        return phi//H
    full=h(range(len(primes)))
    assert full==h(range(len(blocks)))*prod((p-1) for p,r in tail)
    primitive=0
    for mask in product([0,1],repeat=len(primes)):
        miss=[primes[i] for i,t in enumerate(mask) if t==0]
        ht=h([i for i,t in enumerate(mask) if t])
        cost=prod(p-1 for p,r in miss if (p,r) in tail)
        hit={p for p,r in miss if (p,r) in blocks and p>3}
        assert ht*cost*prod(p-1 for p in hit)<=full*(2**len(hit))
        primitive+=(-1)**len(miss)*ht
    # At 2 and 3 an all-block primitive lift is not assumed here.
    print(f"ordinary class number one, pivot and deletion tests: {2**len(primes)} moduli, h={full}, h*={primitive}")
    assert primitive>0

def sign_real(a,b):
    # sign of a+b*phi with phi=(1+sqrt(5))/2
    c=2*a+b
    if b==0: return (c>0)-(c<0)
    if b<0: return -sign_real(-a,-b)
    return 1 if c>=0 or 5*b*b>c*c else -1

def chi5(n):
    return [0,1,-1,-1,1][n%5]

def generators(nmax):
    """Every ideal once, sqrt(N)<=alpha_1<phi sqrt(N), alpha_1 positive."""
    rows=[]
    width=2*(isqrt(nmax)+1)
    for a,b in product(range(-width,width+1),repeat=2):
        n=abs(a*a+a*b-b*b)
        if not 1<=n<=nmax or sign_real(a,b)<=0:continue
        c,e=a*a+b*b,2*a*b+b*b
        if sign_real(c-n,e)>=0 and sign_real(c-n,e-n)<0:
            rows.append((n,a,b))
    counts=Counter(n for n,a,b in rows)
    exact=[0]*(nmax+1)
    for d in range(1,nmax+1):
        for j in range(d,nmax+1,d):
            exact[j]+=chi5(d)
    assert all(counts[n]==exact[n] for n in range(1,nmax+1))
    return rows

def powers(p):
    for a in range(2,p):
        roots=[pow(a,i,p) for i in range(p-1)]
        if len(set(roots))==p-1:
            return {x:i for i,x in enumerate(roots)}
    raise ValueError(p)

def V(x):
    # Inverse Mellin tail for Gamma_R(s)^2 at 1/2
    y=quad(lambda t:k0(2*pi*t)/sqrt(t),x,np.inf,
           epsabs=2e-14,epsrel=2e-13,limit=120)[0]
    return 4*sqrt(pi)*y/(gamma(.25)**2)

def dirichlet_values(p,pc):
    # Hurwitz expansion at 1/2 for theta and for theta times chi_5
    def one(mod,twist):
        return sum(pc[n%p]*twist(n)*complex(mp.zeta(.5,mp.mpf(n)/mod))
                   for n in range(1,mod+1) if n%p and twist(n))/sqrt(mod)
    return one(p,lambda n:1)*one(5*p,chi5)

def mol(a,M,m):
    # Dirichlet inverse of the summed ideal coefficients by rational norm.
    c=[0j]*(M+1)
    c[1]=1
    for d in range(1,M+1):
        for n in range(2,M//d+1):
            c[n*d]-=a[n]*c[d]
    def P(t):return (m*t-1+(1-t)**m)/(m-1)
    return sum(c[n]*P(1-log(n)/log(M))/sqrt(n) for n in range(1,M+1))

def central(p):
    mp.mp.dps=27
    r,s=roots(p)
    C=p*sqrt(5)
    scales=(1.0,1.54)
    nmax=ceil(9*C*max(scales))
    rows=generators(nmax)
    q=p-1
    powers_map=powers(p)
    phases=np.exp((2j*pi/q)*np.arange(q))
    def residual(j,n):
        return phases[(j*powers_map[n%p])%q] if n%p else 0
    def chart(j):return np.array([residual(j,n) for n in range(p)])
    even=[]
    for i,j in product(range(1,q),repeat=2):
        if (i+j)%2 or (i*powers_map[r]+j*powers_map[s])%q:continue
        even.append((i,j))
    assert any(i!=j for i,j in even)
    assert any(i==j for i,j in even)
    weights={l:np.array([0.0]+[V(n/(l*C))/sqrt(n) for n in range(1,nmax+1)])
             for l in (1.0,scales[1],1/scales[1])}
    vals=[]
    asym=ross=wrong=0
    charlist=[]
    for i,j in even:
        u,v=chart(i),chart(j)
        a=np.zeros(nmax+1,dtype=complex)
        for n,b,c in rows:
            a[n]+=u[(b+c*r)%p]*v[(b+c*s)%p]
        assert a[1]==1
        # Tr((b+c phi)/sqrt(5)) = c. This gives additive
        # coordinates (x-y)/(r-s), where x=b+c*r and y=b+c*s.
        fac=pow((r-s)%p,-1,p)
        e=np.exp((2j*pi/p)*np.array([(n*fac)%p for n in range(p)]))
        w=np.dot(u,e)*np.dot(v,np.conj(e))/p
        assert abs(abs(w)-1)<5e-13
        def sf(scale):return np.dot(weights[scale],a)
        L=sf(1.0)+w*sf(1.0).conjugate()
        L2=sf(scales[1])+w*sf(1/scales[1]).conjugate()
        asym=max(asym,abs(L-L2))
        wrong=max(wrong,abs(L-(sf(scales[1])-w*sf(1/scales[1]).conjugate())))
        if i==j:
            ross=max(ross,abs(L-dirichlet_values(p,u)))
        vals.append(L*mol(a,int(p**.84),4))
        charlist.append((i,j))
    assert asym<1e-10 and ross<1e-10 and wrong>.01
    A=sum(vals)/len(vals)
    B=sum(abs(x)**2 for x in vals)/len(vals)
    assert abs(A)**2<=B+1e-12
    print(f"Q(sqrt(5)), f=({p}), {len(vals)} primitive characters, {sum(i!=j for i,j in charlist)} non-norm")
    print(f"  balanced ideal count {len(rows)} through norm {nmax}, asymmetric error {asym:.3g}, Hurwitz error {ross:.3g}, wrong-sign control {wrong:.3g}")
    print(f"  finite M={int(p**.84)}, m=4, |mean|={abs(A):.8f}, second={B:.8f}, ratio={abs(A)**2/B:.8f}")

def local_coefficients():
    # D(u) on a finite set of prime ideals, against independent Euler expansion
    # with a truncated log-polynomial on each of the two norm coordinates.
    mp.mp.dps=40
    Q=[11,11,19,19,29,29,31,31]
    pairs=[(0,0),(1,2),(1|4,2|8),(16|8,32|4),(3|16,12|32)]
    M=900
    def nm(bits):return prod(q for j,q in enumerate(Q) if bits>>j&1)
    def weight(n):
        t=1-mp.log(n)/mp.log(M)
        return (4*t-1+(1-t)**4)/3
    masks={b:nm(b) for b in range(1<<len(Q)) if nm(b)<=M}
    w={b:(-1)**b.bit_count()*weight(n) for b,n in masks.items()}
    count=0
    worst=0
    for A,B in pairs:
        direct=mp.mpf(0)
        derivative=mp.mpf(0)
        for i,ni in masks.items():
            for j,nj in masks.items():
                N=nm((i&~A)|(j&~B))
                base=w[i]*w[j]/N
                direct+=base
                derivative+=base*(mp.log(ni*nj)-2*mp.log(N))
                count+=1
        def expansion(u):
            cols={(1,1):1}
            for j,q in enumerate(Q):
                t=mp.power(q,u)
                if A>>j&1: local=[(1,1,1),(q,1,-t),(1,q,-1/(q*t)),(q,q,mp.mpf(1)/q)]
                elif B>>j&1: local=[(1,1,1),(q,1,-1/(q*t)),(1,q,-t),(q,q,mp.mpf(1)/q)]
                else:local=[(1,1,1),(q,1,-1/(q*t)),(1,q,-1/(q*t)),(q,q,mp.mpf(1)/q)]
                nex={}
                for (l,r),val in cols.items():
                    for a,b,v in local:
                        if l*a>M or r*b>M:continue
                        key=(l*a,r*b)
                        nex[key]=nex.get(key,0)+v*val
                cols=nex
            return sum(weight(l)*weight(r)*v for (l,r),v in cols.items())
        worst=max(worst,abs(expansion(mp.mpf(0))-direct),abs(mp.diff(expansion,0)-derivative))
    assert worst<mp.mpf('1e-34')
    print(f"ratio Euler values and derivatives: {count} signed pairs, max discrepancy {float(worst):.3g}")

if __name__=="__main__":
    projections()
    local_coefficients()
    for p in (29,41):central(p)
