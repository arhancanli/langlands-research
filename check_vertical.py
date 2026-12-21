"""Finite models only. Reconstruct a gamma residue from a tilted height integral."""
import mpmath as mp
mp.mp.dps = 88
j, pi, tau = mp.j, mp.pi, 2*mp.pi
w = mp.mpc("0.73", "-0.16")
L = mp.mpf("1.35")
J = 5
p = 3
def y(i): return tau*i/L
def G(e,z): return mp.gamma(z)*mp.exp(z*(j*e*pi/2-mp.log(tau)))
def phi(t):
    s=w+t
    return mp.exp(4*mp.loggamma(s/2)-2*s*mp.log(pi))/16

terms = [(0,p,1,2-j),(0,-p,-1,2+j),(p,0,-1,1-2*j),(-p,0,1,4+j),(-1,2,1,-3+4*j)]
assert all(r!=s and (r-s)%p==0 for r,s,*_ in terms)
def kernel(a):
    return mp.fsum(c*G(e,-a+j*y(r))*G(-e,-a+j*y(s)) for r,s,e,c in terms)
def filter_prod(a,skip=None):
    return mp.fprod((1-mp.exp(L*(i-a)))**2 for i in range(J+1) if i!=skip)*mp.fprod(
        (1-mp.exp(L*(2*w+a-1+i)))**2 for i in range(J+1))
def reference(m):
    def term(r,s,e,c):
        if s==0: r,s,e=0,r,-e
        if r!=0: return 0
        z=j*y(s)
        return c*G(-e,z)*mp.fprod(h/(h-z) for h in range(1,m+1))
    return mp.fsum(term(*row) for row in terms)
def check(k,m):
    K=abs(k)+2
    t0=m+j*y(k)
    ori=mp.sign(k)
    turn=ori*(pi-1/mp.mpf(K))
    h0=2*mp.log(K)+j*turn
    q2=L**2*filter_prod(m,m)
    lead=phi(t0)
    norm=-(mp.factorial(m)/tau**m)**2
    goal=reference(m)
    # The other gamma row, our filter and the y-lattice reduce by the same
    # imaginary translate. Only the archimedean weight retains the full k.
    step=mp.mpf(1)/25
    cuts=(8,42,84)
    sums=[mp.mpc(0) for _ in cuts]
    zero=mp.mpc(0)
    for side in (-1,1):
        for n in range(-1250,1251):
            off=side*mp.mpf("0.5")+j*n*step
            a=m+off
            delta=-off
            b=kernel(a)*filter_prod(a)/q2*(phi(t0+off)/lead)
            b*=mp.exp(delta*h0)*step*side/tau
            zero-=b/delta
            def F(x):
                return mp.exp(delta*x)*((h0+x)/delta-1/delta**2)
            for i,R in enumerate(cuts):
                sums[i]+=b*(F(side*R)-F(0))
    errs=[abs(norm*v-goal) for v in sums]
    # A contour with the opposite tilt leaves an exponential loss in the
    # reciprocal of the archimedean weight. Omitting the real displacement
    # leaves a loss depending on the order on the right integration line.
    def growth(a,turnval,height):
        s=w+a+j*y(k)
        return mp.re((s-mp.mpf("0.5"))*(height+j*turnval)) - 4*mp.re(mp.loggamma(s/2)) + 2*s.real*mp.log(pi)+mp.log(16)
    good=growth(m,turn,2*mp.log(K))
    wrong=growth(m,-turn,2*mp.log(K))
    drift=(growth(2*m,turn,0)-growth(m,turn,0))-(growth(2*m,turn,2*mp.log(K))-good)
    print("translate",k,"m",m,"residue abs",mp.nstr(abs(goal),7),
          "cutoffs",cuts,"errors",[mp.nstr(e,6) for e in errs],
          "filter value error",mp.nstr(abs(zero),6),
          "log reciprocal",mp.nstr(good,6),
          "wrong turn log cost",mp.nstr(wrong-good,6),
          "missing height log drift",mp.nstr(drift,6),flush=True)
    assert abs(goal)>mp.mpf("1e-6")
    assert errs[2] < mp.mpf("1e-11") and errs[2] < errs[1] < errs[0]
    assert wrong-good> abs(y(k))*5 and abs(drift+2*m*mp.log(K))<mp.mpf("1e-45")
    assert abs(zero)<mp.mpf("1e-15")

if __name__=='__main__':
    if not __debug__: raise RuntimeError("enable assertions")
    for k,m in [(10**8+1,2),(-10**8-1,3),(10**24+1,3),(-10**24-1,2)]:
        check(k,m)
    print("PASS")
