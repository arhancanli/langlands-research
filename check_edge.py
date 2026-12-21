"""Analytic controls. Python -I with mpmath.
Two half-line Mellin integrals with the log height integrated first,
a row and a column sharing their pole, and signed divisor counts."""
import mpmath as mp

mp.mp.dps = 62
I, pi, tau = mp.j, mp.pi, 2*mp.pi
L, p, J, a, k = mp.mpf(2), 3, 4, 1, -1
w = mp.mpc("0.71","0.17")
d1,d2 = 3+mp.sqrt(2), 3-mp.sqrt(2)
def y(j): return tau*j/L
def phase(j): return mp.exp(I*tau*j*a/p)
def D(j,l): return mp.exp(-I*(y(j)*mp.log(d1)+y(l)*mp.log(d2)))
def G(e,z): return mp.gamma(z)*mp.exp(z*(I*e*pi/2-mp.log(tau)))
def filt(t):
    z = w+t
    phi = mp.gamma(z/2)**4/(16*mp.power(pi,2*z))
    r = mp.exp(-L*t)
    s = mp.exp(L*(2*w+t-1))
    return phi*mp.fprod((1-r*mp.exp(L*j))*(1-s*mp.exp(L*j)) for j in range(J+1))**2

terms = [
   (-1, 2, 1, 1, 2-I), (-1,-4, -1,1, 2*I),
   ( 2,-1, 1,-1, 1+I), (-4,-1, -1,-1, I-4),
   ( 1, 4,-1, 1, 8+I), (-3,0, 1,-1, I-7)]
assert all((r-l)%p==0 and r!=l for r,l,*_ in terms)

def C(t,e):
    return mp.fsum(phase(r)*D(r,l)*c*G(e*s,-t+I*y(r))*G(-e*u,-t+I*y(l))
                   for r,l,s,u,c in terms)

def expectation(m,e,wrong=False):
    value = 0
    for r,l,s,u,c in terms:
        coef = c*D(r,l)
        if l==k:
            r,l=l,r
            if not wrong: s,u=-u,-s
        if r!=k: continue
        z = I*y(l-k)
        value += (s*u)**m*G(-e*u,z)*coef*mp.fprod(b/(b-z) for b in range(1,m+1))
    return value

def check(m,e):
    z0 = m+I*y(k)
    circle = [mp.mpf("0.118")*mp.exp(I*tau*r/48) for r in range(48)]
    norm = -(mp.factorial(m)/tau**m)**2/phase(k)
    exact = expectation(m,e)
    wrong = expectation(m,e,True)
    z = norm*mp.fsum(h*C(z0+h,e) for h in circle)/len(circle)
    assert abs(z-exact) < mp.mpf('1e-39')
    assert abs(wrong-exact) > mp.mpf('1e-4')
    # Reconstruct C using the divided Mellin transform. For each half
    # choose the already shifted line m +/- 1/2, with all poles crossed
    # by this shift removed by the filter. The filter is deliberately
    # evaluated on both vertical lines even for terms missing the row.
    # Integrating first in the log height gives the elementary kernel.
    hstep = mp.mpf(1)/20
    line=[]
    truncs=(6,40)
    for side in (-1,1):
        for j in range(-900,901):
            b=z0+side*mp.mpf("0.5")+I*j*hstep
            base=side*hstep/tau*filt(b)*C(b,e)
            line.append((b,base,tuple(mp.exp(side*(z0-b)*u) for u in truncs)))
    answers=[[] for _ in truncs]
    for h in circle:
        t=z0+h
        inv=h/filt(t)
        a0,a1=0,0
        for b,base,(g0,g1) in line:
            rat=base/(t-b)
            side=1 if b.real>m else -1
            if b==line[0][0] or b==line[len(line)//2][0]:
                fac0,fac1=(mp.exp(side*h*u) for u in truncs)
            a0+=rat*(g0*fac0-1)
            a1+=rat*(g1*fac1-1)
        answers[0].append(a0*inv)
        answers[1].append(a1*inv)
    errors=[abs(norm*mp.fsum(x)/len(circle)-exact) for x in answers]
    print("m",m,"eta",e,"contour",mp.nstr(abs(z-exact),6),
          "wrong signs",mp.nstr(abs(wrong-exact),6),
          "heights",truncs,"errors",[mp.nstr(t,6) for t in errors],flush=True)
    assert errors[1] < mp.mpf("1e-10") and errors[1] < errors[0]

def winding(fun):
    v=[fun(mp.exp(I*tau*z/256)) for z in range(256)]
    turns=[mp.arg(y/x) for x,y in zip(v,v[1:]+v[:1])]
    assert max(abs(a) for a in turns)<pi/2
    t=mp.fsum(turns)/tau
    assert abs(t-mp.nint(t))<mp.mpf('1e-49')
    return int(mp.nint(t))

def counts():
    ntests=0
    for N in (160,480,1440):
        for h in (1,2,4,7):
            radius=mp.exp(-mp.mpf("0.1")*N/mp.log(N))
            tiny=mp.exp(-N)
            for b in (0,1,3):
                den=lambda z:z**h
                app=lambda z:z**b
                num=lambda z:z**(h+b)+tiny
                on=lambda f:lambda x:f(radius*x)
                assert tiny < radius**(h+b)-tiny
                assert winding(on(den))==h
                assert winding(on(num))==h+b
                assert winding(on(lambda z:num(z)/den(z)))==b
                # Insufficient comparison on a circle inside every zero.
                rho=mp.root(tiny/100,h+b)
                assert winding(lambda x:num(rho*x)/den(rho*x))==-h
                assert tiny > abs(num(rho*mp.exp(I*pi/(h+b))))
                ntests+=1
    print(ntests,"quotient counts and",ntests,"failed small-circle controls",flush=True)

if __name__=="__main__":
    if not __debug__: raise RuntimeError("enable assertions")
    counts()
    for args in ((2,-1),(3,1)):
        check(*args)
    print("PASS")
