"""Checks for claims/probe.tex. Run with one BLAS thread and Python -I.
Uses independent high-precision and double-precision calculations."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import mpmath as mp
import numpy as np
from scipy import special

spec = spec_from_file_location('orbit', Path(__file__).with_name('check_orbit.py'))
ring = module_from_spec(spec)
spec.loader.exec_module(ring)
mp.mp.dps = 104


def coeff(q, depth):
    c = [mp.mpf(1)]
    for j in range(1, depth+1):
        c.append(-c[-1]*q**(j-1)/(1-q**j))
    a = [mp.fsum(c[j]*c[k-j] for j in range(k+1)) for k in range(depth+1)]
    return c, a


def direct_orbit(t, orb, v, max_n=75):
    lam = (t+mp.sqrt(t*t-4))/2
    q = 1/lam
    tau = 2*mp.pi*mp.j
    A = orb[0]+orb[1]*lam
    B = orb[0]+orb[1]*q
    X, zero = ring.product(orb,ring.conjugate(orb,t),t)
    assert zero == 0
    X = abs(X)
    c, a = coeff(q,42)
    assert max(abs(mp.fsum(x*lam**(j*h) for j,x in enumerate(c)))
               for h in range(7)) < mp.mpf('1e-77')
    assert abs(mp.fsum(j*x for j,x in enumerate(a))) < mp.mpf('1e-70')
    # Exact rational phases to floating point via a quadratic order.
    values = [mp.mpc(0)]
    for n in range(1, max_n+1):
        values.append(mp.fsum(mp.exp(tau*x) for x in ring.exact_angles(t, orb, n)))
    def phi(x):
        return x*mp.exp(-v*x)
    lhs = mp.fsum(values[m]*mp.fsum(x*phi(X*q**(m+j)) for j,x in enumerate(a))
                  for m in range(1, max_n+1))
    # Compute the smooth two-coordinate expression separately. Use the small
    # real embedding for each phase by trace integrality, then sum over j,h.
    def b(j):
        return mp.expm1(tau*(A*lam**j if j <= 0 else -B*q**j))
    samples = {j:b(j) for j in range(-90,91)}
    def csum(j, sign):
        return mp.fsum(x*samples[sign*(j+i)] for i,x in enumerate(c))
    U = {j:csum(j,1) for j in range(-22,23)}
    H = {h:csum(h,-1) for h in range(-22,23)}
    rhs = mp.fsum(x*y*phi(X*lam**(j+h)) for j,x in U.items() for h,y in H.items())
    # The n-th coefficients should have the claimed O((1+n) X q^(2n)) error.
    diffs = []
    H0=2*mp.pi*mp.sqrt(lam*X)*(1+q)/(1-q)
    def bound(n):
        # Keep the actual constants. The original pair estimate is convolved
        # with |a_i|; for i>=n we lost the affine term and a correlation.
        def pair(m):
            return (2*mp.pi)**2*lam*X*q**(2*m)*((2*m+1+2*q*q/(1-q*q))/(1-q**m)
                                                    +m*q**m/(1-q**m)**2)
        return mp.fsum(abs(c0)*(pair(n-i) if i<n else i-n+3*H0)
                       for i,c0 in enumerate(a))

    for n in [2,4,9,12,19,24]:
        L = mp.fsum(x*values[n-j] for j,x in enumerate(a[:n]))
        R = mp.fsum(csum(j,1)*csum(-n-j,-1) for j in range(-n-18,19))
        assert abs(L-R)<=bound(n)
        diffs.append((abs(L-R)/((1+n)*X*q**(2*n)),abs(L-R)/bound(n)))
    # Diagnostic against the absolute majorant on the computed range.
    height_bound=mp.fsum(bound(n)*phi(X*q**n) for n in range(1,max_n+1))
    height_bound+=mp.fsum(2*H0*mp.fsum(map(abs,a))*phi(X*q**n) for n in range(-30,1))
    assert abs(lhs-rhs)<=height_bound
    return X, lhs, rhs, max(t[0] for t in diffs), max(t[1] for t in diffs), abs(lhs-rhs)/height_bound


def test_orbit():
    print('Unit orbit with lambda + 1/lambda = 6, v = 0.84, 104 digits')
    # Scale by ordinary integers. Actual error can oscillate.
    table = [direct_orbit(6,(3*t,t),mp.mpf('0.84')) for t in (1,4,16,64,256,1024,4096,16384,65536,262144,1048576,4194304)]
    for X, L, R, _, _, _ in table:
        err = abs(L-R)
        print('D*N = %10d    abs error %-11s   scaled %.5f' %
              (X,mp.nstr(err,5),float(X*err/(1+mp.log(X)))))
    print('Max scaled coefficient error',mp.nstr(max(t[3] for t in table),7))
    print('Largest ratios to the computed majorants, pair and total',
          mp.nstr(max(t[4] for t in table),6),mp.nstr(max(t[5] for t in table),6))
    assert abs(table[-1][1]-table[-1][2]) < mp.mpf('1e-3')


LAM = 3+2*np.sqrt(2.)
ELL = np.log(LAM)
OMEGA = 2*np.pi/ELL
V = 0.84


def mellin(p, r, k, l, step=0.045):
    # Mellin-Barnes inversion of K. The shift in both Q factors is a period.
    u = np.arange(-int(42/step), int(42/step)+1)*step
    s = 1.62+1j*u
    z = 1-s
    Q = np.ones_like(z)
    for j in range(28):
        Q *= 1-np.exp((-z-j)*ELL)
    def gamma_pair(p,k):
        t = z+1j*k*OMEGA
        return (np.exp(special.loggamma(t)-np.log(2*np.pi)*t)
                *(np.exp(1j*np.pi*t/2)+(-1)**p*np.exp(-1j*np.pi*t/2)))
    return step/(2*np.pi*ELL**2)*np.sum(special.gamma(s)*np.exp(-s*np.log(V))
                                          *Q**2*gamma_pair(p,k)*gamma_pair(r,l))


def torus(n, p, r):
    x = np.arange(n)*ELL/n
    J = np.arange(-8,10)
    # Periodize the elementary phases directly at each log-grid point.
    u = np.exp(J[:,None]*ELL+x[None,:])
    c,_ = coeff(1/mp.mpf(LAM),12)
    B = sum(float(a)*np.expm1(2j*np.pi*u*LAM**i) for i,a in enumerate(c))
    values = (B+B.conj(), B-B.conj())
    H = np.zeros((n,n),complex)
    base = np.exp(x[:,None]+x[None,:])
    for h in range(-16,6):
        ii = np.nonzero((h-J >= J[0]) & (h-J <= J[-1]))[0]
        jj = h-J[ii]-J[0]
        X = base*LAM**h
        H += (values[p][ii].T@values[r][jj])*(X*np.exp(-V*X))
    return H


def bump(x):
    # Width ELL plus two transition zones. The normalized smooth step has
    # the identity S(t) + S(1-t)=1, so shifts add to one exactly.
    t = np.clip((0.68-np.abs(x)/ELL)/0.36,1e-12,1-1e-12)
    return special.expit(1/(1-t)-1/t)


def rotated(p,r,k,l,step=0.023):
    # integrate the x variable exactly and rotate the y contour for each sign
    t=np.arange(-50,3,step)
    z=1+1j*k*OMEGA
    cc,_=coeff(1/mp.mpf(LAM),11)
    total=0
    for eps in (1,-1):
        y=np.exp(t+eps*1j*np.pi/4)
        ph=sum(float(d)*np.exp(2j*np.pi*eps*y*LAM**i) for i,d in enumerate(cc))
        A=sum(float(d)*((V*y-2j*np.pi*LAM**i)**(-z)+(-1)**p*(V*y+2j*np.pi*LAM**i)**(-z))
              for i,d in enumerate(cc))
        total+=eps**r*np.sum(ph*A*y**(1+1j*l*OMEGA))
    return total*special.gamma(z)*step/ELL**2


def lattice_direct(T,k,l,origin=(0,0),modulus=1):
    # Sign-projected value on the positive quadrant. A reflected sample in
    # another sign quadrant is a real evaluation, not a field conjugation.
    bound = np.exp(0.68*ELL)
    aa = np.arange(origin[0], T*bound+1,modulus)
    bb = np.arange(origin[1]-int(T*bound/modulus)*modulus,T*bound+1,modulus)
    u = aa[:,None] + np.sqrt(2.)*bb[None,:]
    v = aa[:,None] - np.sqrt(2.)*bb[None,:]
    sel = (u>T/bound)&(u<T*bound)&(v>T/bound)&(v<T*bound)
    u,v = u[sel],v[sel]
    x,y = np.log(u), np.log(v)
    phase = np.exp(1j*OMEGA*(k*x+l*y))
    area = bump(x-np.log(T))*bump(y-np.log(T))/(u*v)
    vol = 2*np.sqrt(2.)*modulus**2/ELL**2
    J=np.arange(-8,8)
    c,_=coeff(1/mp.mpf(LAM),8)
    shift=np.zeros((len(J)+len(c)-1,len(J)))
    for i,w in enumerate(c):
        shift[i+np.arange(len(J)),np.arange(len(J))]=float(w)
    scales=LAM**np.arange(J[0],J[-1]+len(c))
    def subs(t,odd):
        phase=2*np.pi*t[:,None]*scales[None,:]
        return (2*np.sin(phase) if odd else 2*(np.cos(phase)-1))@shift
    def vals(t,z):
        a=subs(t,False)
        b=subs(z,True)
        h=np.zeros_like(t)
        for r in range(-15,4):
            X=t*z*LAM**r
            ii=np.nonzero((r-J>=J[0])&(r-J<=J[-1]))[0]
            jj=r-J[ii]-J[0]
            h+=np.sum(a[:,ii]*b[:,jj],axis=1)*X*np.exp(-V*X)
        return h*1j
    # Centering both coordinates leaves the periodic sum unchanged.
    fun=np.empty(len(x),dtype=complex)
    for start in range(0,len(x),16000):
        s=slice(start,start+16000)
        t=np.exp(x[s]-ELL*np.rint(x[s]/ELL))
        z=np.exp(y[s]-ELL*np.rint(y[s]/ELL))
        fun[s]=vals(t,z)
    return vol*np.sum(area*phase*fun),vol*np.sum(area*phase.conj()*fun),len(x)

def test_mellin():
    global V
    print("Comparison of complex-ray Laplace integration with Mellin inversion")
    cases = [(0,0,0,0), (0,1,1,-1), (1,0,0,2), (1,1,1,2)]
    for v in (.84,10.,78.,210.):
        V=v
        errs = [abs(rotated(*args)-mellin(*args)) for args in cases]
        print('v=%g   four comparisons, largest absolute discrepancy %.6g' % (V,max(errs)))
        assert max(errs)<1e-12
    V=.84
    raw=torus(1024,0,0).mean()
    print('Under-resolved 1024-square real grid error, v=.84, constant mode',
          '%.6g' % abs(raw-mellin(0,0,0,0)))
    print('Direct lattice samples on the sign-projected kernel, k=1, l=-1')
    for v in (.84,210.):
        V=v
        expect=mellin(0,1,1,-1)
        for modulus,origin in [(1,(0,0)), (3,(1,1))]:
            for T in [15,60,180,360]:
                obs,wrong,cnt=lattice_direct(T,1,-1,origin,modulus)
                print('v=%g mod %d T=%3d  %7d samples  error %.5g  reversed phase %.5g'
                      %(v,modulus,T,cnt,abs(obs-expect),abs(wrong-expect)))
            if v==210.:
                assert abs(obs-expect)<1e-6 and abs(wrong-expect)>1e-3
            else:
                assert abs(obs-expect)<abs(wrong-expect)


if __name__=='__main__':
    assert __debug__
    test_orbit()
    test_mellin()
    print('Numerical controls passed. The coarse real-grid result is not an accuracy test.')
    print('The computations do not test continuation in w.')
