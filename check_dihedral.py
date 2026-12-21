"""Independent floating-point falsification tests for ANGULAR.md.

Over Q(i), restrict the standard two-dimensional S3 representation for
T^3 - T - 1. The conductor is (23). Work at the trace different 2i.
The series is unnormalized by a constant, common to every point and derivative.
Requires NumPy and SciPy. These tests supply no proof of analytic continuation.
"""
import cmath
from functools import lru_cache
from math import exp, pi, sqrt
import numpy as np
from scipy.special import k0, gamma
from scipy.integrate import quad_vec

def mul(u, v, p):
    a,b,c = u
    x,y,z = v
    c3, c4 = b*z+c*y, c*z
    return ((a*x+c3)%p, (a*y+b*x+c3+c4)%p, (a*z+b*y+c*x+c4)%p)

@lru_cache(None)
def local(p):
    if p == 23:
        return 1, 0  # inertia invariants form the trivial line
    if pow(p,11,23) == 22:
        t,d = 0,-1
    else:
        e,u,v = p,(1,0,0),(0,1,0)
        while e:
            if e&1:
                u = mul(u,v,p)
            v = mul(v,v,p)
            e //= 2
        t,d = (2 if u == (0,1,0) else -1),1
    return (t*t-2*d, d*d) if p%4 == 3 else (t,d)

@lru_cache(None)
def coeff(p, j):
    if j==0:
        return 1
    t,d = local(p)
    return t if j==1 else t*coeff(p,j-1)-d*coeff(p,j-2)

def sieve(maxnorm):
    spf = list(range(maxnorm+1))
    for i in range(2,int(sqrt(maxnorm))+1):
        if spf[i] == i:
            for j in range(i*i,maxnorm+1,i):
                if spf[j] == j:
                    spf[j] = i
    return spf

def gauss_coeff(n,g,spf):
    ans = 1
    while n>1:
        p = spf[n]
        e = 0
        while n%p == 0:
            n //= p
            e += 1
        if p%4 == 1:
            f = 0
            while g%p == 0:
                g //= p
                f += 1
            ans *= coeff(p,e-f)*coeff(p,f)
        elif p%4 == 3:
            assert e%2==0
            ans *= coeff(p,e//2)
        else:
            ans *= coeff(p,e)
    return ans

class Form:
    def __init__(self,R):
        spf = sieve(R*R)
        x,y = np.mgrid[1:R+1,0:R]
        good = x*x+y*y <= R*R
        a,b = x[good],y[good]
        N = a*a+b*b
        A = np.fromiter((gauss_coeff(int(n),int(g),spf)
            for n,g in zip(N,np.gcd(a,b))),dtype=float,count=len(a))
        keep = A!=0
        ind = np.nonzero(keep)[0][np.argsort(N[keep])]
        self.z = (a+1j*b)[ind]
        self.r = np.sqrt(N[ind])
        self.a = A[ind]
        self.R = R

    def jet(self,x,y,k=0,l=0,cut=52):
        assert y>0 and cut <= 2*pi*y*self.R
        stop = self.r.searchsorted(cut/(2*pi*y),side='right')
        z = self.z[:stop]
        w = (self.a[:stop]*y*k0(2*pi*y*self.r[:stop]))*(pi*z)**k*(-pi*z.conj())**l
        phase = (2*pi*x)*z
        if (k-l)%4==0:
            ph = 2*(np.cos(phase.imag)+np.cos(phase.real))
        else:
            ph = sum(u**(k-l)*np.exp(1j*(u*phase).imag) for u in (1,1j,-1,-1j))
        return np.sum(w*ph)

def rel(a,b,floor=1e-11):
    return abs(a-b)/max(abs(a),abs(b),floor)

def exercise(R=340,cut=52):
    f = Form(R)
    prime, q = 3+2j,13
    P = abs(prime)
    assert local(13)[1]==1
    lam = local(q)[0]
    assert local(2)==(-1,1) and local(23)==(1,0)
    print(f"R={R} cut={cut} nonzero ideals={len(f.a)} lambda(3+2i)={lam}")
    # Rational vertical identities. At 23 the lower-right entries lie
    # in the kernel of the central character. These matrices may use Γ₀.
    vertical = []
    for a,b,c in ((1,0,23),(prime,-4,23),(prime,-6,23j)):
        d = (1+b*c)/a
        assert abs(d-round(d.real)-1j*round(d.imag))<1e-11,(a,b,c,d)
        for y in (0.039,0.045,0.051):
            l = f.jet(a/c,1/(abs(c)**2*y),cut=cut)
            r = f.jet(-d/c,y,cut=cut)
            vertical.append(rel(l,r))
    print(f"vertical max relative {max(vertical):.3g}")
    assert max(vertical)<5e-9
    # Noncentral x values prevent accidental vanishing from Gaussian units.
    hecke, bad = [],[]
    for x,y in ((.071+.143j,.33),(.211-.09j,.357)):
        for k,l in ((0,0),(1,0),(0,2),(1,1),(4,0),(0,4)):
            g = prime**k*prime.conjugate()**l
            a = P*lam*f.jet(x,y,k,l,cut)
            b = g*f.jet(prime*x,P*y,k,l,cut)
            c = sum(f.jet((x-j)/prime,y/P,k,l,cut) for j in range(q))/g
            hecke.append(rel(a,b+c))
            if k!=l:
                bad.append(rel(a,b+c*g/g.conjugate()))
    print(f"Hecke jets max relative {max(hecke):.3g}, wrong phase {max(bad):.3g}")
    assert max(hecke)<1e-8 and max(bad)>0.1
    # Functional equation at the cusp 0. Test the predicted power y^(-2m).
    fricke = []
    for y in (.096,.177,.233,.31):
        for k in (0,4):
            v = f.jet(0,y,k,0,cut)
            w = (-1/(23*y*y))**k*f.jet(0,1/(23*y),0,k,cut)
            fricke.append(rel(v,w))
    print(f"Fricke jets max relative {max(fricke):.3g}")
    assert max(fricke)<1e-8
    # Compare Mellin inversion at an interior point of absolute convergence
    # to a separate sum over Gaussian ideals with the angular phase.
    s = 4.0+.25j
    def integral(y):
        return (y**(2*s+2)*f.jet(0,y,4,0,cut)
                +23**(1-2*s)*y**(4-2*s)*f.jet(0,y,0,4,cut))
    M,err = quad_vec(integral,1/sqrt(23),20.,epsabs=1e-12,epsrel=1e-12)
    L = np.sum(f.a*(f.z/f.r)**4*f.r**(-2*s))
    expect = pi**(-2*s)*gamma(s+2)**2*L
    print(f"angular Mellin relative {rel(M,expect):.3g}, quadrature estimate {err:.2g}")
    assert rel(M,expect)<5e-10
    # Lower-unipotent differences. For u=23 b/prime the finite action can
    # be computed by a triangular matrix at infinity, and independently
    # by first passing to the cusp 0 with the Fricke matrix.
    # The dual local integral on units averages its multiplier to -q/(q-1).
    checks, projected, reversed_phase = [],[],[]
    for k in (0,4):
        phase=(prime.conjugate()/P)**k
        def scaled(x,y):
            return y**(k+1)*f.jet(x,y,k,0,cut)
        for y in (.45,.56,.72):
            dual=[]
            for b in range(1,q):
                j=(-pow(23*b,-1,q))%q
                a=(1+23*b*j)/prime
                assert abs(a-round(a.real)-1j*round(a.imag))<1e-10
                tri=y**(k+1)*prime**(-2*k)*f.jet(j/prime,y/q,k,0,cut)
                fr=y**(k+1)*(-1/(23*y*y))**k*f.jet(b/prime,1/(23*y),0,k,cut)
                checks.append(rel(tri,fr,1e-4))
                dual.append(fr)
            orig=scaled(0,y)
            lhs=sum(dual)/(q-1)-orig
            mid=lam*scaled(0,y/P)
            end=scaled(0,y/q)
            def prediction(z):
                return -q/(q-1)*(orig-z*mid+z*z*end)
            projected.append(rel(lhs,prediction(phase),1e-4))
            if k:
                reversed_phase.append(rel(lhs,prediction(phase.conjugate()),1e-4))
    print(f"lower translates max {max(checks):.3g}, local polynomial {max(projected):.3g}, wrong dual phase {max(reversed_phase):.3g}")
    assert max(checks)<3e-8 and max(projected)<3e-8 and max(reversed_phase)>.1
    return f

if __name__ == '__main__':
    exercise()
