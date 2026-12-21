"""Exact finite tests for the split-prime transfer note.
No local Whittaker oracle or floating point evaluator is required.
Use python3 -I check_transfer.py.
"""
from collections import Counter
from fractions import Fraction as R
from itertools import product
from math import lcm


def lift(p, a, exponent):
    """Lift the selected square root of 2."""
    assert (a*a-2) % p == 0
    m = p
    for _ in range(exponent-1):
        a += m*(-((a*a-2)//m)*pow(2*a,-1,p) % p)
        m *= p
        assert (a*a-2) % m == 0
    return a


def order(x,p):
    return next(j for j in range(1,p) if pow(x,j,p)==1)


def mul(a,b):
    r,s,t,u = a
    v,w,x,y = b
    return (r*v+s*x,r*w+s*y,t*v+u*x,t*w+u*y)


def inv(a):
    r,s,t,u = a
    d=r*u-s*t
    return (u/d,-s/d,-t/d,r/d)


def frame(p,r,z):
    h = R(p)**(1-r)
    return (h/p,0,0,R(p)) if not z else (h,h*pow(z,-1,p)/p,0,R(1))


def shift(c,Y):
    return mul((1,0,c,1),Y)


def same_coset(Y,W,p):
    a,b,c,d = mul(inv(Y),W)
    # Both determinants are p^(1-r).
    assert a*d-b*c == 1
    return all(x.denominator % p for x in (a,b,c,d))


def local_test(p,root,extra):
    # K=Q(sqrt(2)), b=3+sqrt(2), first meet the level at b, then the test prime.
    h=lcm(order(3-6,7),order(3+2*root,p))*p**extra
    v=lift(p,root,8)
    eps=pow(3+2*v,h,p**8)
    r=1
    while r<8 and (eps-1) % p**(r+1)==0:
        r+=1
    assert extra<r<8
    kappa=(eps-1)//(p**r)%p
    modulus=p**(r+1)
    F=[frame(p,r,z) for z in range(p)]
    counts=Counter()
    for u,d,eta in product(range(p),(1,3+v),(1,-1)):
        a=u*eta*d*pow(kappa,-1,p)%p
        # Test a positive representative and a later one to detect period errors.
        for n in (a or p,a+2*p):
            un=pow(eps,n,modulus)
            cinv=pow(eta*d,-1,modulus)
            c=(un-1)*cinv % modulus
            c2=(1-pow(un,-1,modulus))*cinv % modulus
            assert c==c2==u*p**r
            for z in range(p):
                assert same_coset(F[(z+u)%p],shift(c,F[z]),p)
                counts["cosets"]+=1
                if z+u==p:
                    counts["exceptional"]+=1
        if u and (eta*d-1)%p:
            # Keep the old progression used for d=eta=1. It must give a wrong permutation.
            wrong_n=u*pow(kappa,-1,p)%p
            wrong_c=(pow(eps,wrong_n,modulus)-1)*cinv%modulus
            assert not same_coset(F[u],shift(wrong_c,F[0]),p)
            counts["wrong"]+=1
        if extra and u:
            # Omitting the auxiliary diagonal scaling fails as soon as r>1.
            assert not same_coset(frame(p,1,u),shift(c,frame(p,1,0)),p)
            counts["unscaled"]+=1
    print(f"p={p:2d} branch={root:2d} power={h:6d} r={r}  cosets={counts['cosets']:6d}  "
          f"wrong progression={counts['wrong']:4d}  unscaled={counts['unscaled']:4d}")
    return counts


def finite(p):
    C=Counter()
    # Character identity as a group-ring equality before taking nontrivial characters.
    for z in range(p):
        quotients=[(1-z*pow(u,-1,p))%p for u in range(1,p)]
        assert sorted(quotients)==([1]*(p-1) if z==0 else [0]+list(range(2,p)))
        C["characters"]+=p-2
    # The progression phase sum as a multiset of exponents in the cyclotomic ring.
    for k,l in product(range(p),repeat=2):
        for a in (0,1,p-1):
            ph=sorted((-k*j-l*(-a-j))%p for j in range(p))
            assert ph==([k*a%p]*p if k==l else list(range(p)))
            C["phase"]+=1
    # Euler correction, with formal independent Satake monomials through degree 9.
    def sym(j):
        return Counter({(i,j-i):1 for i in range(j+1)})
    def prod_shift(w,D,h,k,factor):
        for (a,b),v in D.items():
            w[(a+h,b+k)]+=v*factor
    for j in range(10):
        # (p-1)(B0-H) from the two kinds of local shell.
        act=Counter()
        prod_shift(act,sym(j-2),1,1,p*(p-1))
        prod_shift(act,sym(j),0,0,-(p-1) if j else 1)
        rhs=Counter()
        prod_shift(rhs,sym(j),0,0,1)
        prod_shift(rhs,sym(j-1),1,0,-p)
        prod_shift(rhs,sym(j-1),0,1,-p)
        prod_shift(rhs,sym(j-2),1,1,p*p)
        assert all(act[t]==rhs[t] for t in set(act)|set(rhs))
        C["shells"]+=1
    return C


if __name__=="__main__":
    print("Exact split-prime controls in Q(sqrt(2))")
    total=Counter()
    for p in (17,23,31,41):
        roots=[j for j in range(p) if (j*j-2)%p==0]
        assert len(roots)==2
        for root,extra in product(roots, (0,1)):
            total.update(local_test(p,root,extra))
        total.update(finite(p))
    print("All finite checks passed.")
    for k in sorted(total):
        print(k,total[k])
    print("No analytic hypothesis is checked here.")
