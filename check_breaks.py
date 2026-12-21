"""Exact controls for breaks.tex. No floating point approximations."""
from functools import lru_cache
from itertools import product
from math import gcd
from fractions import Fraction


def polynomial_division(a,b):
    """Monic b, coefficients lowest first."""
    assert b[-1] == 1
    a = list(a)
    q = [0]*(len(a)-len(b)+1)
    for j in reversed(range(len(q))):
        q[j] = c = a.pop()
        if c:
            for i,x in enumerate(b[:-1]):
                a[i+j] -= c*x
    return tuple(q), tuple(a)


@lru_cache(None)
def cyclotomic(n):
    poly = (-1,) + (0,)*(n-1) + (1,)
    for d in range(1,n):
        if n % d == 0:
            poly, r = polynomial_division(poly,cyclotomic(d))
            assert not any(r)
    return poly


def reduce_sum(exponents,n):
    c = [0]*n
    for e in exponents:
        c[e % n] += 1
    return polynomial_division(c,cyclotomic(n))[1]


def cubic():
    # E = Q_7(z), z^3 = 7. Ring coordinates x + y z + w z^2.
    # We deliberately use raw coordinates, without evaluating on the
    # stationary residue class first.
    units = [(x,y,w) for x in range(1,7) for y,w in product(range(7),repeat=2)]
    F = lambda v: v % 7
    def cat(v,w):
        x,y,t = v
        a,b,c = w
        return F(x*a),F(x*b+y*a),F(x*c+y*b+t*a)
    def exponent(sign,v):
        x,y,w = v
        inv = pow(x,-1,7)
        a,b = y*inv,w*inv
        return F(3*(b-4*a*a+sign*a))
    def orbit(j, v):
        x,y,w = v
        return x,F(y*2**j),F(w*2**(2*j))
    chars = set()
    for sign in (1,-1):
        for v,w in product(units, repeat=2):
            assert exponent(sign,cat(v,w)) == F(exponent(sign,v)+exponent(sign,w))
        for j in range(3):
            chars.add(tuple(exponent(sign,orbit(j,v)) for v in units))
        assert all(exponent(sign,(x,0,0)) == 0 for x in range(1,7))
        assert exponent(sign,(1,0,1)) == 3
    assert len(chars) == 6
    print("degree three, six distinct characters; unit product checks",2*len(units)**2)
    # Cubic multiplication matrix has rows (x,7w,7y), (y,x,7w), (w,y,x).
    def norm(x,y,w):
        return x*(x*x-7*w*y)-7*w*(y*x-7*w*w)+7*y*(y*y-x*w)
    logs = {pow(3,j,7):j for j in range(6)}
    teich = {x:pow(x,7,49) for x in range(1,7)}
    assert all(pow(v,6,49)==1 and v%7 == k for k,v in teich.items())
    def unit_log(u):
        return ((u*pow(teich[u%7],-1,49))%49-1)//7
    for v in units:
        assert F(norm(*v)) == F(v[0]**3)
    for i in range(6):
        gs = []
        for sign in (1,-1):
            # psi_E(u/z^2) has seventh-root exponent 3w.
            e = [6*(3*w-exponent(sign,(x,y,w)))-7*i*logs[norm(x,y,w)%7]
                 for x,y,w in units]
            gs.append(reduce_sum(e,42))
        assert any(gs[0]) and gs[0] == gs[1]
        predicted = reduce_sum((6*3*(4*a*a-a) for a in range(7) for _ in range(7)),42)
        assert gs[0] == predicted
    print("all six tame unit characters, 294 terms per sum, exact equality")
    units4 = [(x,y,w) for x in range(49) if x%7 for y,w in product(range(7),repeat=2)]
    for x,y,w in units4:
        r = teich[x%7]
        a,b,c = (y*pow(r,-1,7))%7,(w*pow(r,-1,7))%7,unit_log(x)
        assert unit_log(norm(x,y,w)) == F(3*c+a**3-3*a*b)
    assert unit_log(norm(1+7,0,0)) == 3
    for j,i in product(range(1,7),range(6)):
        gs = []
        for sign in (1,-1):
            # psi_E(u/z^3) has forty-ninth-root exponent 3x.
            e = [6*3*x-42*(exponent(sign,(x,y,w))+j*unit_log(norm(x,y,w)))
                 -49*i*logs[norm(x,y,w)%7] for x,y,w in units4]
            gs.append(e)
        lhs, rhs = [reduce_sum(e,294) for e in gs]
        assert any(lhs) and any(rhs) and lhs != rhs
        shift = 42*pow(j,-1,7)
        assert lhs == reduce_sum((t+shift for t in gs[1]),294)
        if j == 1 and i == 0:
            assert lhs == reduce_sum([18+42*(3*4-3-1)]*49,294)
            assert rhs == reduce_sum([18+42*(3*4+3-1)]*49,294)
    print("all 36 depth-one unit characters, 2058 terms per sum, exact ratio zeta_7^(j^-1)")
    print("all 2058 norm expansions checked by determinants")



def spectrum():
    cases = valuations = endpoints = 0
    for n in range(3, 66):
        for b in range(2, 4*n+1):
            if gcd(n, b) != 1:
                continue
            imin = pow(b, -1, n)
            ipls = n - imin
            amin = (imin*b-1)//n
            apls = (ipls*b+1)//n
            assert amin + apls == b and amin * ipls + 1 == apls * imin
            assert min(imin,ipls) <= n//2 < max(imin,ipls)
            cases += 1
            for m in range(1,n):
                # Direct search for any term of valuation one. An integral
                # u=mt further than m/n from md fails even the l=1 bound.
                expected = set()
                for i,a,s in [(imin,amin,1),(ipls,apls,-1)]:
                    if m % i == 0:
                        k = m//i
                        assert 0 < k < n
                        assert s*(i*b-n*a) == 1
                        expected.add((k*a,i))
                observed = set()
                for u in range(max(0,(m*b-m+n-1)//n), (m*b+m)//n+1):
                    gap = m*b-n*u
                    assert gap
                    # j*b and -j*b are the possible valuation classes,
                    # depending on which leading factor is removed.
                    for j in range(1, m+1):
                        valuations += 1
                        if j*abs(gap) > m: continue
                        if (j*b*(1 if gap>0 else -1)-1) % n == 0:
                            observed.add((u,j))
                assert observed == expected, (n,b,m,observed,expected)
                endpoints += len(observed)
                if m <= n//2:
                    assert all(j == min(imin,ipls) for _,j in observed)
                if b%n == n-1 and m < n-1:
                    assert all(n*u>m*b for u,_ in observed)
                if b == 2:
                    assert bool(observed) == (m in (n//2,n//2+1,n-1))
    print("coprime input pairs",cases,"valuation candidates",valuations,
          "matching degree/depth endpoints",endpoints)


if __name__ == "__main__":
    cubic()
    spectrum()
