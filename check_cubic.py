#!/usr/bin/env python3
"""Independent checks for claims/cubic.tex. Python -I with NumPy, SciPy, mpmath.

Exact integer cyclotomic comparisons, finite character transforms, and a
floating point test of the fixed-conductor AFE on L(s,chi)^3 over Q.
The latter is a model for the identities, not a cusp form or an error test.
"""
from itertools import product
from math import gcd, prod, sqrt, pi, ceil
from functools import lru_cache
import numpy as np
from scipy.special import loggamma
import mpmath as mp


def factors(n):
    data = []
    p = 2
    while p * p <= n:
        r = 0
        while n % p == 0:
            n //= p
            r += 1
        if r:
            data.append((p, r))
        p += 1
    if n > 1:
        data.append((n, 1))
    return data


def reduce_zero(count, p):
    # A polynomial of degree below m=p^r vanishes at exp(2*pi*i/m)
    # iff its p consecutive blocks of length m/p are identical.
    tab = count.reshape((p, -1))
    return bool((tab[1:] == tab[0]).all())


def check_local_exact(p, r, disc=None, all_z=False):
    """R=Z/(m), or (Z/(m))[j]/(j^2-disc) inert. The additive
    character here is exp(2*pi*i*(a+2b)/m) on a+bj."""
    m = p**r
    degree = 1 + int(disc is not None)
    if disc is None:
        disc = 0
    else:
        assert pow(disc % p, (p-1)//2, p) == p-1
    q = m**degree
    pts = np.arange(q, dtype=np.int64)
    x, y = pts % m, pts // m
    norm = (x*x - disc*y*y) % m
    good = norm % p != 0
    x, y, norm = x[good], y[good], norm[good]
    assert len(x) == q - q//(p**degree)
    def mul(a, b, c, d):
        return (a*c + disc*b*d) % m, (a*d + b*c) % m
    def tag(a, b):
        return (a+2*b) % m
    unit_inv = np.array([pow(int(n), -1, m) for n in norm])
    ix, iy = x*unit_inv % m, -y*unit_inv % m
    assert all(np.all(a == b) for a, b in zip(mul(x, y, ix, iy),(1, 0)))
    cx, cy = mul(*mul(x, y, x, y), x, y)
    cubic = cx + m*cy
    units = x + m*y
    kappa = 1 if r % 2 == 0 or pow(-3, (p**degree-1)//2, p) == 1 else -1
    zset = set(map(int, units)) if all_z else {
        int(cubic[i]) for i in (0, len(cubic)//3, len(cubic)//2, -1)}
    if not all_z:
        missing = set(map(int,units)) - set(map(int,cubic))
        if missing:
            zset.add(min(missing))
    expected = {}
    actual = {}
    for z in zset:
        expected[z] = np.bincount((3*tag(x[cubic==z],y[cubic==z]))%m,
                                  minlength=m) * (kappa*q)
        actual[z] = np.zeros(m,dtype=np.int64)
    for j in range(0, len(x), 96):
        sl = np.s_[j:j+96]
        ia, ib = mul(ix[sl,None],iy[sl,None],ix[None,:],iy[None,:])
        s = tag(x[sl,None],y[sl,None]) + tag(x[None,:],y[None,:])
        for z in zset:
            za, zb = z % m, z // m
            v = (s+ia*(za+2*zb)+ib*(disc*zb+2*za)) % m
            actual[z] += np.bincount(v.ravel(), minlength=m)
    for z in zset:
        assert int(actual[z].sum()) == len(x)**2
        assert reduce_zero(actual[z]-expected[z], p), (p,r,disc,z)
    # Controls ensure the model distinguishes a wrong phase and sign.
    wrong = np.bincount((2*tag(x[cubic==1],y[cubic==1]))%m, minlength=m) * (kappa*q)
    assert not reduce_zero(actual[1]-wrong,p)
    assert not reduce_zero(actual[1]+expected[1],p)
    print(f"exact local p={p}, r={r}, f={degree}, |R|={q}, sign={kappa:+d}, z={len(zset)}, pairs={len(zset)*len(x)**2}")
    return len(zset)


def check_local():
    choices = [(p,2,None,True) for p in (5,7,11,13)]
    choices += [(5,3,None,True), (7,3,None,True), (11,3,None,False),
                (5,4,None,False), (7,4,None,False),
                (5,2,2,False), (7,2,-1,False)]
    total = sum(check_local_exact(*args) for args in choices)
    print(f"cyclotomic equalities={total}, phase/sign negative controls={2*len(choices)}")



def phi(q):
    return prod((p-1)*p**(r-1) for p,r in factors(q))


def phistar(q):
    return prod(p-2 if r==1 else (p-1)**2*p**(r-2) for p,r in factors(q))


@lru_cache(None)
def table(q):
    """Rows are the primitive *ideal* Dirichlet characters, extended by zero."""
    assert q>1 and gcd(6,q)==1
    X = np.ones((1,q),dtype=complex)
    for p,r in factors(q):
        m, t = p**r, (p-1)*p**(r-1)
        z = next(b for b in range(2,m) if b%p and
                 all(pow(b,t//h,m)!=1 for h,_ in factors(t)))
        log = np.full(m, -1, dtype=np.int64)
        log[[pow(z,j,m) for j in range(t)]] = np.arange(t)
        inds = np.arange(q)%m
        exp = np.arange(1,t)
        if r>1:
            exp = exp[exp%p!=0]
        local = np.exp((2j*pi/t)*((exp[:,None]*log[inds])%t))
        local[:,log[inds]<0] = 0
        X = (X[:,None,:]*local[None,:,:]).reshape(-1,q)
    assert X.shape==(phistar(q),q)
    return X


def e_table(m, b=1):
    return np.exp((2j*pi/m)*(np.arange(m)*b%m))


def k_res(q):
    """CRT product of additive hyper-Kloosterman sums, including the
    omitted-character correction at every prime of exponent one."""
    K = np.ones(q,dtype=complex)
    for p,r in factors(q):
        m = p**r
        e = e_table(m, pow(q//m,-1,m))
        A = np.zeros(m,dtype=complex)
        if r==1:
            a,b = np.meshgrid(np.arange(1,p),np.arange(1,p))
            i = np.array([0]+[pow(t,-1,p) for t in range(1,p)])
            for u in range(1,p):
                A[u] = e[(a+b+u*i[a*b%p])%p].sum()/p + 1/(p*(p-1))
        else:
            kappa = 1 if r%2==0 or pow(-3,(p-1)//2,p)==1 else -1
            x = np.arange(m,dtype=np.int64)
            x = x[x%p!=0]
            np.add.at(A,x**3%m,kappa*e[3*x%m])
        K *= A[np.arange(q)%m]
    return K


def primitive_proj(q,a):
    """Sum of all primitive characters at a via conductor inversion."""
    n = np.asarray(a)
    val = np.ones_like(n, dtype=np.int64)
    for p,r in factors(q):
        t = p**r
        val *= (p-1)*p**(r-1)*(n%t==1) - phi(t//p)*((n-1)%(t//p)==0)
    return val*(np.gcd(n,q)==1)


def check_spectrum():
    worst = 0.
    cells = 0
    for q in (5,7,11,13,25,35,49,55,77,121,125,169,175,245,343,385,625):
        X = table(q)
        e = e_table(q)
        g = X @ e
        assert np.max(abs(abs(g)**2-q))<2e-10
        assert np.max(abs(X.sum(axis=0)-primitive_proj(q,np.arange(q))))<2e-10
        K = k_res(q)
        K2 = (g**3) @ X.conj()/(q*phi(q))
        err = np.max(abs(K-K2))
        assert err<5e-11,(q,err)
        worst = max(err,worst)
        assert abs(np.vdot(K,K)-q*phistar(q)/phi(q))<2e-9
        x = np.arange(q)
        k = len(factors(q))
        for b in range(1,q):
            if gcd(b,q)!=1: continue
            S = np.fft.ifft(K*np.conj(K[b*x%q]))*q
            ref = q*primitive_proj(q,b)/phi(q)
            assert abs(S[0]-ref)<2e-9
            assert np.all(abs(S) <= 12**k*q**(2/3)*np.gcd(gcd(q,b-1),x)+1e-8)
            if len(factors(q))==1 and factors(q)[0][1]>=2:
                check = np.zeros(q,complex)
                for r in x[(x**3-b)%q==0]:
                    d = np.zeros(q,complex)
                    u = x[np.gcd(x,q)==1]
                    np.add.at(d,u**3%q,e[3*(1-r)*u%q])
                    check += q*np.fft.ifft(d)
                assert np.max(abs(S-check))<2e-9
            cells += q
    print(f"finite spectrum moduli=17, correlations={cells}, worst transform error={worst:.3g}")


def mellin_weights(parity, step, mesh):
    """Weight for Gamma_R(s+parity)^3 with even test exp(0.08*s^2)."""
    from scipy.interpolate import CubicSpline
    height = ceil(24/step)
    t = np.arange(-height,height+1)*step
    s = 1+1j*t
    a = (0.5+parity)/2
    coeff = (step/(2*pi))*np.exp(0.08*s*s
                + 3*(loggamma(a+s/2)-loggamma(a)-np.log(pi)*s/2))/s
    grid = np.arange(-13.,5.01,mesh)
    weights = []
    for start in range(0,len(grid),512):
        z = grid[start:start+512]
        v = np.exp(-z)*(np.exp(-1j*z[:,None]*t) @ coeff)
        assert np.max(abs(v.imag))<2e-11
        weights.extend(v.real)
    return CubicSpline(grid,weights,extrapolate=False)


def d3(n):
    # d2 followed by convolution with one.
    d2 = np.zeros(n+1,dtype=np.int64)
    for i in range(1,n+1):
        d2[i::i] += 1
    d = np.zeros_like(d2)
    for k in range(1,n+1):
        d[k::k] += d2[k]
    assert list(d[:13])==[0,1,3,3,6,3,9,3,10,6,9,3,18]
    return d


def hurwitz(q):
    with mp.workdps(40):
        z = np.array([0]+[complex(mp.zeta(mp.mpf('0.5'),mp.mpf(i)/q))
                           for i in range(1,q)])
    return (table(q) @ z / sqrt(q))**3


def check_afe():
    # Direct Hurwitz versus two independently assembled forms of the AFE.
    # Fine and coarse use distinct vertical and interpolation grids.
    scales = (0.74, 1.37)
    grids = ((0.158,0.0022,82.),(0.12,0.00145,135.))
    qs = (5,7,11,25,35,49,77,121,125,175)
    nmax = ceil(max(qs)**1.5 * max(scales) * 136)
    d = d3(nmax)
    worst, worst_agg, worst_mutant, checks, char_count = 0.,0.,1e100,0,0
    direct = {q:hurwitz(q) for q in qs}
    for step,mesh,cutoff in grids:
        weights = [mellin_weights(a,step,mesh) for a in (0,1)]
        for q in qs:
            X = table(q)
            g = X @ e_table(q)
            K = k_res(q)
            u = np.arange(q)
            for scale,parity in product(scales,range(2)):
                sign = (-1)**parity
                choose = np.abs(X[:,q-1]-sign)<1e-9
                assert choose.any()
                def fold(Y):
                    N = int(Y*cutoff)
                    assert N<=nmax
                    n = np.arange(1,N+1)
                    v = weights[parity](np.log(n/Y)) * d[n]/np.sqrt(n)
                    assert np.isfinite(v).all()
                    return np.bincount(n%q,weights=v,minlength=q)
                H = q**1.5
                V,B = fold(H*scale),fold(H/scale)
                central = direct[q][choose]
                G = (g[choose]/(1j**parity * sqrt(q)))**3
                values = X[choose] @ V + G * (X[choose].conj() @ B)
                err = np.max(abs(values-central))
                assert err<4e-8, (parity,q,scale,err)
                worst = max(worst,err)
                char_count += len(central)
                for num,den in ((1,1),(2,1),(1,2),(2,3),(3,2)):
                    b = num*pow(den,-1,q)%q
                    ib = pow(b,-1,q)
                    target = 2*(central @ X[choose,b].conj())/phistar(q)
                    first = V @ (primitive_proj(q,ib*u)+sign*primitive_proj(q,-ib*u))/phistar(q)
                    pref = 1j**(-3*parity)*phi(q)/(sqrt(q)*phistar(q))
                    dual = pref * (B @ (K[b*u%q]+sign*K[-b*u%q]))
                    err = abs(first+dual-target)
                    assert err<4e-8, (q,b,parity,scale,err)
                    worst_agg = max(worst_agg,err)
                    if parity==1:
                        wrong = abs(first-dual-target)
                        worst_mutant = min(worst_mutant,wrong)
                    checks += 1
    assert worst_mutant > 1e-7
    print(f"AFE: {char_count} individual comparisons, {checks} weighted moments in two grids, two splits, both signs")
    print(f"Hurwitz worst individual={worst:.3g}, worst projected={worst_agg:.3g}, closest wrong odd sign={worst_mutant:.3g}")


def check_log_orbits():
    """Spectral lifts vs summed generators over Q(sqrt(5)), at inert primes.
    Split t into (t,-t) and use exp(i t log|x_1/x_2|).
    Test the primitive, Gauss-cubed Poisson identity for a Gaussian g."""
    w = (1+sqrt(5))/2
    L = 2*np.log(w)
    worst, changes, cases = 0., [], 0
    for p in (7,13,17):
        q = p*p
        # Residues a+b*w, w^2=w+1.
        def mul(x,y):
            a,b = x%p,x//p
            c,d = y%p,y//p
            return (a*c+b*d)%p+p*((a*d+b*c+b*d)%p)
        def power(x,n):
            t = 1
            for _ in range(n%(q-1)):
                t = mul(t,x)
            return t
        gen = next(g for g in range(2,q) if
                   all(power(g,(q-1)//ell)!=1 for ell,_ in factors(q-1)))
        orbit = [power(gen,k) for k in range(q-1)]
        assert len(set(orbit))==q-1 and 0 not in orbit
        ind = np.zeros(q,dtype=np.int64)
        ind[orbit] = np.arange(q-1)
        X = np.exp(2j*pi*((np.arange(1,q-1)[:,None]*ind[None,:])%(q-1))/(q-1))
        X[:,0] = 0
        trace = np.array([(2*(x%p)+x//p)%p for x in range(q)])
        e = e_table(p)[trace]
        gauss = X.conj() @ e
        assert np.max(abs(abs(gauss)**2-q))<5e-10
        # Physical space uses the three-variable hyper-Kloosterman sum.
        # Group-ring convolution by FFT in exponent order.
        hp = np.fft.ifft(np.fft.fft(e[orbit])**3)/q + 1/(q*(q-1))
        ker = np.zeros(q,complex)
        ker[orbit] = hp
        assert np.max(abs((gauss**3) @ X / (q*(q-1)) - ker))<2e-10
        for s1,s2 in product(range(2),repeat=2):
            keep = (abs(X[:,p-1]-(-1)**(s1+s2))<1e-8)
            theta = np.angle(X[keep,p]*(-1)**s2)
            t = (2*pi*np.arange(-25,26)[None,:]-theta[:,None])/L
            for a,b in ((1,0),(1,1),(2,3),(4,-1),(0,1),(1,-3),(7,5)):
                z = a%p+p*(b%p)
                if z==0: continue
                D = np.log(abs((a+b*w)/(a+b*(1-w))))
                sign = (-1)**(int(a+b*w<0)*s1+int(a+b*(1-w)<0)*s2)
                for center,width in ((1.27,2.3),(-3.14,0.77)):
                    vals = np.exp(-0.5*((t-center)/width)**2+1j*t*D)
                    direct = (gauss[keep]**3/q**1.5 * X[keep,z] * sign) @ vals.sum(axis=1)
                    dual = 0j
                    for j in range(-35,36):
                        U = D+j*L
                        coeff = (L*width/sqrt(2*pi))*np.exp(-0.5*(width*U)**2+1j*center*U)
                        zj = mul(z,power(p,j))
                        for minus in (0,1):
                            zz = mul(zj,p-1) if minus else zj
                            dual += coeff*sign*(-1)**(s2*j+minus*(s1+s2))*ker[zz]
                    dual *= (q-1)/(2*sqrt(q))
                    assert abs(dual-direct)<2e-9,(p,a,b,s1,s2,center,direct,dual)
                    worst = max(worst,abs(dual-direct))
                    changes.append(abs(2*dual-direct))
                    cases += 1
    assert max(changes)>1
    print(f"real quadratic dual Poisson identity, cases={cases}, max error={worst:.3g}, missing torsion worst={max(changes):.3g}")


def check_pair_counts():
    from collections import Counter
    cases = 0
    for R in (20,55,130,237):
        ideals = [q for q in range(R,2*R) if gcd(q,6)==1]
        divs = {q:[d for d in range(1,q+1) if q%d==0] for q in ideals}
        fmax = max(len(factors(q)) for q in ideals)
        # Clear the denominator in 2^(-omega(q)) exactly.
        W = {q:2**(fmax-len(factors(q))) for q in ideals}
        count = Counter()
        for q in ideals:
            for d in divs[q]:
                count[d]+=W[q]
        value = sum(gcd(i,j)*x*y for i,x in count.items() for j,y in count.items())
        sums = Counter()
        for q in ideals:
            for g in divs[q]:
                sums[g] += W[q]*prod(e+1 for _,e in factors(q//g))
        assert value == sum(phi(g)*y**2 for g,y in sums.items())
        cases+=sum(len(d) for d in divs.values())**2
    print(f"paired divisors over Z, weighted gcd expansion, contributor pairs={cases}")


def check_local_weights():
    # Two local models, including a unitary complementary pair. Compute
    # the rational product on circles and compare against coefficient
    # convolution after clearing a Laurent polynomial.
    primes = (5,7)
    pars = [(5**.23*np.exp(.44j),5**(-.23)*np.exp(.44j),np.exp(-.88j)),
            (np.exp(.6j),np.exp(-1.13j),np.exp(.53j))]
    terms = {(0,0):1,(1,-1):.3+.4j,(-2,0):-.13j,(1,0):.4,(0,2):.15j}
    # Nonnegative P=|A|^2.
    P = {}
    for (i,j),a in terms.items():
        for (k,l),b in terms.items():
            P[i-k,j-l] = P.get((i-k,j-l),0)+a*b.conjugate()
    n = 256
    z = e_table(n)
    polys = []
    hs = []
    for prime,alpha in zip(primes,pars):
        U = np.ones(n,complex)
        seq = np.zeros(n,complex)
        seq[0] = 1
        for a in alpha:
            U /= (1-a*z/sqrt(prime))
            seq = np.convolve(seq,(a/sqrt(prime))**np.arange(n))[:n]
        polys.append(U)
        hs.append(seq)
    V = np.outer(*polys)
    A = sum(c*z[:,None]**i*z[None,:]**j for (i,j),c in P.items())
    assert np.max(abs(A.imag))<2e-13 and A.real.min()>-1e-12
    expected = sum(c*hs[0][-i]*hs[1][-j] for (i,j),c in P.items() if i<=0 and j<=0)
    assert abs(np.mean(A*V)-expected)<2e-12
    denominator = np.mean(abs(V)**2)
    B = np.zeros((n+8,n+8),complex)
    for (i,j),c in P.items():
        B[i+4:i+4+n,j+4:j+4+n] += c*np.outer(*hs)
    vterms = np.sum(abs(B)**2)/denominator
    vgrid = np.mean(abs(A*V)**2)/denominator
    assert abs(vterms-vgrid)<2e-11
    print(f"local Euler projection and cleared coefficient Parseval, errors={abs(np.mean(A*V)-expected):.3g}, {abs(vterms-vgrid):.3g}")


def check_line_split():
    # Exact determinant-group partition for integral denominators in
    # the rational model of the local density argument. a,c need not
    # form a primitive pair. Compare sieving the points with the two stages.
    from collections import defaultdict
    all_cells = 0
    for a,c in ((30,7),(90,21),(56,18),(143,-21),(143,0),(7,5)):
        g = gcd(a,c)
        d = a//g
        small = (2,3,5,7,11,13)
        first = [p for p in small if d%p==0]
        second = [p for p in small if d%p]
        lines = defaultdict(list)
        direct = []
        for y in range(160,405):
            for u in range((y*c)//a - 3, (y*c)//a + 4):
                h = a*u-y*c
                assert h%g==0
                lines[h//g].append((y,u))
                direct.append((y,u,tuple(y%p==0 for p in small)))
        out = []
        for h,pts in lines.items():
            y0,u0 = pts[0]
            for y,u in pts:
                t = (y-y0)//d
                assert (y0+t*d,u0+t*(c//g))==(y,u)
                pattern = {p:h%p==0 for p in first}
                for p in second:
                    pattern[p] = t%p == (-y0*pow(d,-1,p))%p
                out.append((y,u,tuple(pattern[p] for p in small)))
        assert sorted(out)==sorted(direct)
        all_cells += len(out)
    print(f"determinant and line parameter divisibility patterns over Z, points={all_cells}")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions are required")
    check_local()
    check_spectrum()
    check_afe()
    check_log_orbits()
    check_pair_counts()
    check_local_weights()
    check_line_split()
    print("PASS. Floating point diagnostics are not interval bounds.")
