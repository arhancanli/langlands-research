"""Direct tests of multiple interacting blocks in cutoff.tex.

Use F=F_p((T)), B=F_p((w)), E=F_p((z)), T=w^k and w=z^N.
Here n=k*N divides p-1. The k characters of the center are conjugates
of one B-character of depth u, and each block is split at (Nu-1)/N.
The tests compare full products of exact Gauss sums, including a potential
collision at one or more leading coefficients. No predicted quotient is
used to evaluate those products.
"""
from functools import lru_cache
from math import gcd
from pathlib import Path
from runpy import run_path


def check(p,k,N,u):
    n = k*N
    assert (p-1)%n==0 and k>1 and N>1 and gcd(u,k)==1 and 0<u<p
    local=run_path(str(Path(__file__).with_name("equal_local.py")), {"residue_prime":p})
    gauss, raw, plus, pull, multiply, evaluate, monomial, norm_generator = (
        local[name] for name in ["gauss","gauss_direct","plus","pull","multiply",
                                 "evaluate","monomial","norm_generator"])
    H=N*u
    b=H-1
    P2=p*p
    assert H<P2
    r=next(r for r in range(2,p) if pow(r,n,p)==1 and
           all(pow(r,l,p)!=1 for l in range(1,n)))
    # Check the analytic norm-generator formula independently, by
    # multiplying all conjugates before dropping non-base coordinates.
    for i in range(1,H+1):
        v=[1]+[0]*H
        for h in range(N):
            v=multiply(v,monomial(H,i,pow(r,i*h*k,p)))
        assert v[::N] == norm_generator(u,i,N,1)
        assert not any(v[i] for i in range(H+1) if i%N)

    def char_at(j):
        # Character of E trivial on the lower generators, satisfying
        # all Frobenius relations. Allow a generator of order p^2.
        t=[0]*(H+1)
        t[j]=p
        if j%p==0:
            t[j//p]=1
        return tuple(t)

    def test_at(j,c=1):
        # B-character with pure monomial representative c w^(-j).
        return tuple([0]+[p*k*c*((-1)**(j//i+1))*pow(j//i,-1,p)%P2
                         if j%i==0 else 0 for i in range(1,u+1)])

    def scale(x,c):
        return tuple(a*c%P2 for a in x)

    def conjugate(t,h):
        return tuple([0]+[evaluate(t,monomial(H,i,pow(r,h*i,p))) for i in range(1,H+1)])

    # D = Ind_E/F (N_E/B^* alpha . xi). Start with xi of depth b/N.
    center=pull(test_at(u),H,N)
    negcenter=scale(center,-1)
    xi=char_at(b)
    theta=plus(center,xi)
    assert len({conjugate(theta,h) for h in range(n)})==n
    shifts=[plus(conjugate(theta,h),negcenter) for h in range(k)]
    candidates=[j for j in range(1,b) if j%n]
    diff={j:[conjugate(char_at(j),h) for h in range(k)] for j in candidates}
    for j in candidates:
        assert not any(char_at(j)[n::n])
        assert all(plus(theta,char_at(j)) != conjugate(theta,h) for h in range(n))

    def times(left,right):
        # Work in Z[x]/Phi_{p^2} with exact integer coefficients.
        tmp=[0]*P2
        rterms=[(i,b) for i,b in enumerate(right) if b]
        for i,a in enumerate(left):
            if a:
                for j,b0 in rterms:
                    tmp[(i+j)%P2]+=a*b0
        for j in range(p):
            v=tmp[P2-p+j]
            if v:
                for i in range(j,P2,p):
                    tmp[i]-=v
        return tuple(tmp[:P2-p])

    @lru_cache(None)
    def unit_sum(t):
        l=max(i for i,a in enumerate(t) if a)
        assert l in (b,H)
        assert all(t[i*p]==p*t[i]%P2 for i in range(1,H//p+1))
        val=gauss(t[:l+1],n)
        if H<=4 and p<=7:
            assert val==raw(t[:l+1],n)
        assert any(val)
        return val

    def evaluate_all(t):
        prod=(1,)
        for a in t:
            prod=times(prod,unit_sum(a))
        assert any(prod)
        return prod

    bad={x for x in range(p)
         if any((s[H]+x*center[H])%P2==0 for s in shifts)}
    assert len(bad)==k and 0 in bad
    good=set(range(p))-bad
    assert len(good)>=n-k+1
    count=0
    special=lower=high=0
    for j in candidates:
        g=b-j
        # Each branch uses exactly the test variations in its argument.
        if g%N==0:
            # Mixed difference at the matched center.
            tests=[(0,g//N,v) for v in range(p)]
            special+=1
        elif p*(g+1)<=H:
            # Character variation includes collision nodes.
            depth=(g+N-g%N)//N
            tests=[(x,depth,v) for x in range(1,n+1) for v in range(p)]
            high+=1
        elif j<N:
            tests=[(x,1,0) for x in sorted(good)]
            lower+=1
        else:
            tests=[(x,u-j//N,v) for x in sorted(good) for v in range(p)]
            lower+=1
        distinct=0
        for x,d0,v in tests:
            change=plus(scale(center,x),pull(test_at(d0,v),H,N))
            left=[plus(t,change) for t in shifts]
            right=[plus(t,h) for t,h in zip(left,diff[j])]
            assert all((a[H]!=0)==(b1[H]!=0) for a,b1 in zip(left,right))
            distinct+=evaluate_all(left)!=evaluate_all(right)
        count+=len(tests)
        assert distinct>0,(p,k,N,u,j,tests)
    print(f"p={p} n={n} k={k} N={N} u={u} b={b} collisions={len(bad)} "
          f"layers={len(candidates)} mixed={special} log={lower} shallow={high} "
          f"product_comparisons={count} sums={unit_sum.cache_info().currsize}")


if __name__=="__main__":
    for args in [(5,2,2,3),(7,2,3,1),(7,2,3,3),(7,2,3,5),
                 (7,3,2,5),(11,2,5,5),(11,5,2,7),(13,3,4,7),
                 (13,4,3,7),(13,6,2,5)]:
        check(*args)
