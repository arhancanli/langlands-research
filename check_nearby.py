"""Equal-characteristic independent controls for nearby.tex, p=5.

Work directly in F_p[u]/(u^(H+1)). The additive phase is the last
coefficient of a product of units. No logarithm over the top ramification
layers and no local constant variation formula is used to evaluate sums.
All multiplicative phases are integer exponents modulo p^2.
"""
from itertools import product
from math import gcd
from fractions import Fraction
from pathlib import Path
from runpy import run_path

p = 5
P2 = p*p
local = run_path(str(Path(__file__).with_name("equal_local.py")), {"residue_prime": p})
gauss, gauss_direct, plus, pull, multiply, inv = (
    local[name] for name in ["gauss","gauss_direct","plus","pull","multiply","inv"])


def family(n,b):
    """All inducing characters trivial on F^*, with fixed last coordinate 1."""
    basis = [i for i in range(1,b+1) if i%p and i%n]
    choices = []
    assert b < P2 and gcd(n,b)==1
    for i in basis:
        if i == b:
            choices.append([p])
        elif p*i == b:
            choices.append(range(1,P2,p))
        elif p*i < b:
            choices.append(range(P2))
        else:
            choices.append(range(0,P2,p))
    for vals in product(*choices):
        t = [0]*(b+1)
        for i,v in zip(basis,vals):
            t[i]=v
            if p*i <= b:
                t[p*i]=p*v % P2
        assert t[b]==p
        yield tuple(t)


def twist(n,m,a,sign,v,L=0,delta=0,scale=1,shallow=0):
    # T=z^n, z=z0*u^m, w=u^n. P=F(w), alpha=c(w) w^-a.
    # (c(w))^m = (-1)^(m+1)*A^sign*z0^(-na) with A=v+delta*T^L.
    assert a<p and gcd(n*a,m)==1
    z,c0 = next((z,c) for z in range(1,p) for c in range(1,p)
                if (pow(c,m,p)*pow(z,n*a,p)-(-1)**(m+1)*pow(v,sign,p))%p==0)
    c = [c0]+[0]*(a-1)
    if delta and m*L<a:
        # Solve the power series equation coefficient by coefficient.
        A = [v]+[0]*(a-1)
        A[m*L] = delta*pow(z,n*L,p)%p
        for i in range(1,a):
            for val in range(p):
                c[i]=val
                valm = [1]+[0]*(a-1)
                for _ in range(m):
                    valm = multiply(valm,c)
                lhs = multiply(valm,A)[i] if sign<0 else valm[i]
                rhs = 0 if sign<0 else (-1)**(m+1)*A[i]
                if (lhs*pow(z,n*a,p)-rhs)%p==0:
                    break
            else:
                raise AssertionError("root not found")
    # On 1+w^i use the prescribed character (4), here all depths a<p.
    nu = [0]*(a+1)
    for i in range(1,a+1):
        nu[i] = p*((m*scale*sum(c[a-i*j]*(-1)**(j+1)*inv(j)
                                  for j in range(1,a//i+1)))%p)
    if shallow:
        assert shallow < a
        # Generate a dual basis, one coordinate per filtration layer.
        nu[shallow] = (nu[shallow]+p)%P2
    return z,tuple(nu)


def verify(n,b,m,limit=None):
    lower = m*b%n==1
    sign = 1 if lower else -1
    a,rem = divmod(m*b-sign,n)
    assert a>=1 and rem==0
    H = max(m*b,n*a)
    K = min((H-1)//(2*n),H//(n*p)+1)
    theta = list(family(n,b))
    assert len(theta)==p**(b-1-b//n)
    if limit and limit<len(theta):
        theta = theta[::len(theta)//limit][:limit]
    tests = [twist(n,m,a,sign,x) for x in range(1,n+1)]
    for L in range(1,(b-1)//n+1):
        for x in range(1,n):
            tests.append(twist(n,m,a,sign,x,L,1))
    if b>=p:
        for x in range(1,n+1):
            for k in range(0,K+1):
                tests.append(twist(n,m,a,sign,1,scale=x,shallow=k))
    tests = list(dict.fromkeys(tests))
    cols = []
    direct = 0
    base = {}
    for i,(z,nu) in enumerate(tests):
        if z not in base:
            base[z]=[pull(t,H,m,z) for t in theta]
        npull=pull(nu,H,n)
        col=[]
        for row,epull in enumerate(base[z]):
            char = plus(epull,npull)
            assert len(char)==H+1 and char[-1]
            assert all(char[p*i]==p*char[i]%P2 for i in range(1,H//p+1))
            gs = gauss(char,n*m)
            assert any(gs)
            if H<=6 and (row in [0,len(theta)-1] or H<=4):
                assert gs==gauss_direct(char,n*m)
                direct+=1
            col.append(gs)
        cols.append(col)
    signatures = list(zip(*cols))
    assert len(set(signatures))==len(theta), (n,b,m,len(set(signatures)),len(theta))
    print(f"p={p} n={n} b={b} m={m} t={Fraction(a,m)} H={H} "
          f"tests={len(tests)} separated={len(theta)} full_unit_sums={direct}")


if __name__=="__main__":
    for n,b,m in [(3,2,1),(3,2,2),(3,4,1),(3,4,2),(3,5,1),(3,5,2),
                  (4,3,1),(4,3,3),(4,5,1),(4,5,3),(3,7,1)]:
        verify(n,b,m)
