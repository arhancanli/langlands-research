"""Independent tests of the filtered Mellin line and residue signs.
Requires mpmath. Use Python with -I. Finite models only."""
import mpmath as mp

mp.mp.dps = 64
i, pi = mp.j, mp.pi
q2 = mp.sqrt(2)
lam = 3 + 2 * q2
ell = mp.log(lam)
omega = 2 * pi / ell
w0 = mp.mpc("0.767", "0.207")
b = (3+q2, 3-q2)
one = (mp.mpf(1), mp.mpf(1))
phases = (-1, 1)
signs = [(s, t) for s in phases for t in phases]
indices = list(range(-2, 3))
off = [(k, l) for k in indices for l in indices if k != l]

def phi(s):
    return mp.gamma(s/2)**4 / (16*pi**(2*s))

def G(x, z):
    return mp.gamma(z) * (2*pi)**(-z)*mp.exp(i*x*pi*z/2)

def mult(z, j):
    return 1-mp.exp(ell*(z+j))

def filt(s, J, complete=True):
    p = 1
    for j in range(J+1):
        power = 1 if j == J and not complete else 2
        p *= (mult(w0-s, j)*mult(w0+s-1, j))**power
    return p

def panel(a, h, zmax, jmax):
    # Deliberate repeated index. A single filter zero cannot kill both poles.
    # The same nodes support both height directions and the negative control.
    out = [0j]*(jmax+1)
    control = 0j
    v = mp.mpf("1.314")
    for m in range(-zmax, zmax+1):
        s = a+i*m*h
        z = w0-s
        f = phi(s)*G(-1,z)**2*v**(mp.mpf("0.5")-s)
        P = 1
        for j in range(jmax+1):
            A = mult(z,j)*mult(w0+s-1,j)
            if j == jmax:
                control += f * P * A
            P *= A*A
            out[j] += f * P
    return [u*h/(2*pi) for u in out], control*h/(2*pi)

def line_checks():
    print("Two gamma poles in one summand. Filtered contour controls")
    J = 2
    h = mp.mpf("0.016")
    steps = int(54/h)
    lines = [mp.mpf("0.5")] + [w0.real+j+mp.mpf("0.75") for j in range(J+1)]
    totals = [panel(a,h,steps,J) for a in lines]
    for j in range(J+1):
        cv = totals[0][0][j]
        others = [z[0][j] for z in totals[1:j+2]]
        err = max(abs(cv-x) for x in others) / max(1,abs(cv))
        print("  J", j, " common integral", mp.nstr(cv,10), " max error", mp.nstr(err,5))
        assert err < mp.mpf("1e-28")
    delta = totals[0][1]-totals[-1][1]
    # Cauchy check for just one copy of the last zero, at s=w0+J
    s = w0+J
    def f(z):
        return phi(z)*G(-1,w0-z)**2*mp.mpf("1.314")**(mp.mpf("0.5")-z)*filt(z,J,False)
    R = contour(f, s)
    print("  One missing zero changes the integral by", mp.nstr(abs(delta),8),
          " residue discrepancy",mp.nstr(abs(delta+R)/abs(R),5))
    assert abs(delta)>1
    assert abs(delta+R) < mp.mpf("1e-25")*abs(R)

def contour(f, s, nodes=36):
    # Positive small circle, midpoint trapezoidal quadrature
    hs = [mp.mpf("0.042")*mp.exp((2*j+1)*pi*i/nodes) for j in range(nodes)]
    return mp.fsum(f(s+h)*h for h in hs)/nodes

def coeff(k,l,s,t):
    if (k,l) not in off:
        return 0
    return mp.mpc((s+2*t+3*k+5*l)**2%17-7, (s*l+2*t*k+4*k*l+3*s)**3%19-8)/11

def scaled(d,k,l,s,t):
    return coeff(k,l,s,t)*d[0]**(-i*omega*k)*d[1]**(-i*omega*l)

def gamma_sum(z,d,e):
    gs = {(s,k):G(s,z+i*k*omega) for s in phases for k in indices}
    logs = {(k,l):d[0]**(-i*omega*k)*d[1]**(-i*omega*l) for k,l in off}
    return mp.fsum(logs[k,l]*coeff(k,l,s,t)*gs[e*s,k]*gs[-e*t,l]
                   for k,l in off for s,t in signs)

def scalar(d,e,p,k,r,bad=False):
    return mp.fsum((s*t)**p*G(-e*t,i*omega*r)
        *(scaled(d,k,k+r,s,t)+scaled(d,k+r,k,(-t if not bad else t),-s))
        for s,t in signs)

def expected(d,e,k,m,bad=False):
    return mp.fsum(scalar(d,e,m%2,k,l-k,bad=bad)*
       mp.fprod(j/(j-i*omega*(l-k)) for j in range(1,m+1)) for l in indices if l!=k)

def residue_checks():
    errs, controls = [], []
    for d in one,b:
        for e in phases:
            for k in -2,0,1:
                for m in 1,2,9,12:
                    z = -m-i*k*omega
                    val = mp.factorial(m)**2/(2*pi)**(2*m)*contour(lambda x:gamma_sum(x,d,e),z)
                    errs.append(abs(val-expected(d,e,k,m)))
                    controls.append(abs(val-expected(d,e,k,m,bad=True)))
    print(len(errs), " leading-row residue comparisons, max absolute error",mp.nstr(max(errs),5))
    print("  Opposite column sign control, minimum discrepancy",mp.nstr(min(controls),5))
    assert max(errs)<mp.mpf("1e-34") and min(controls)>mp.mpf("1e-10")

def slopes():
    # Absolute convergence to the nonzero periodic function from the high residues
    print("Residue approximation at log phase by a continuous Fourier polynomial")
    errs = []
    for m in (11,101,1001,10001):
        d,e,k = b,1,0
        value = mp.fsum(scalar(d,e,1,k,l-k)*mp.gamma(1-i*omega*(l-k))*
                        m**(i*omega*(l-k)) for l in indices if l!=k)
        exact = mp.fsum(scalar(d,e,1,k,l-k)*mp.gamma(1-i*omega*(l-k))*
                        mp.gamma(m+1)/mp.gamma(m+1-i*omega*(l-k))
                        for l in indices if l!=k)
        errs.append(abs(exact-value))
        print("  m",m," difference",mp.nstr(errs[-1],6))
    assert errs[-1]<errs[0]/200
    print("Synthetic finite coefficients. No arithmetic pole or vanishing is inferred.")

if __name__=="__main__":
    line_checks()
    residue_checks()
    slopes()
