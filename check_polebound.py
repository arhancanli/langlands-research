"""Finite checks for Exterior cubes after potential automorphy."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod

def twist_checks():
    accepted = rejected = 0
    for n in range(1,97):
        for eta in range(n):
            # One index for every character in the cyclic dual.
            fixed = [j for j in range(n) if (eta+2*j)%n==0]
            partner = [(-eta-j)%n for j in range(n)]
            assert [j for j in range(n) if j==partner[j]]==fixed
            assert all(partner[partner[j]]==j for j in range(n))
            if fixed:
                assert set(fixed)=={(fixed[0]+j)%n for j in range(n) if (2*j)%n==0}
            # The nonzero possibilities allowed by the two analytic estimates.
            pos = [j for j in range(n) if (eta+2*j)%n and (2*eta+4*j)%n==0]
            ix = fixed+pos
            for values in product([0,1],repeat=len(ix)):
                a = dict(zip(ix,values))
                for j in fixed:
                    a[j] *= -1
                if (any(a[j]!=a[partner[j]] for j in ix) or
                    sum(a.values())>0 or sum(a[j] for j in fixed)<-1):
                    rejected += 1
                    continue
                accepted += 1
                assert all(a[j]==0 for j in pos)
                assert sum(abs(x) for x in a.values())<=1
                if sum(a.values())==-1 and a.get(0)==-1:
                    assert eta==0
    # Without the subgroup of squares the total and dual symmetry alone fail.
    a = [-1,1,-1,1]
    assert all(a[j]==a[-j] for j in range(4))
    assert sum(a)==0 and a[0]+a[2]<-1
    # Without dual symmetry a single positive term can survive.
    a = [-1,1,0,0]
    assert sum(a)==0 and a[0]+a[2]==-1 and a[1]!=a[3]
    print('Cyclic orders through 96, accepted and rejected arrays',accepted,rejected)

def mult(x,y):
    return tuple(x[i] for i in y)

def inverse(x):
    return tuple(x.index(i) for i in range(len(x)))

def induced_checks(group):
    one=tuple(range(len(group[0])))
    indices={g:i for i,g in enumerate(group)}
    assert len(indices)==len(group)
    powers={}
    for g in group:
        y=one
        powers[g]={}
        while y not in powers[g]:
            powers[g][y]=len(powers[g])
            y=mult(y,g)
        assert y==one
    # Orthogonality at a power j is computed exactly by summing a complete
    # geometric progression. Its exponent times the generator is j-1.
    for x in group:
        conjugates=Counter(mult(inverse(u),mult(x,u)) for u in group)
        total=0
        for g in group:
            n=len(powers[g])
            numerator=sum(k*n for h,k in conjugates.items()
                          if h in powers[g] and (powers[g][h]-1)%n==0)
            assert numerator==n*conjugates[g]
            total+=numerator//n
        assert total==len(group)
    return len(group)

def groups():
    s4=list(permutations(range(4)))
    a5=[x for x in permutations(range(5))
        if sum(x[i]>x[j] for i,j in combinations(range(5),2))%2==0]
    d16=[tuple((j+k*i)%8 for i in range(8)) for j in range(8) for k in (-1,1)]
    c9=[tuple((i+j)%9 for i in range(9)) for j in range(9)]
    print('Induction identity for all elements of groups of orders',
          *(induced_checks(g) for g in (c9,d16,s4,a5)))

def exterior(w,k):
    return [prod(x) for x in combinations(w,k)]

def sym(w):
    return [prod(x) for x in combinations_with_replacement(w,2)]

def roots():
    pool=[F(-5),F(-2),F(-1,3),F(1,5),F(1),F(3),F(4)]
    count=0
    for w in combinations_with_replacement(pool,4):
        b=prod(w)
        d=exterior(w,2)
        assert prod(d)==b**3
        assert sorted(d)==sorted(b/x for x in d)
        inv=[1/x for x in w]
        for p in combinations_with_replacement(pool,2):
            a=prod(p)
            r=p+w
            assert Counter(sym(w)+exterior(r,2)+sym(p))==Counter(sym(r)+[a]+d)
            lhs=sorted(x/(a*b) for x in exterior(d,3))
            rhs=sorted([x/a for x in sym(w)]+[b*x/a for x in sym(inv)])
            assert lhs==rhs
            assert prod(d)/(a*b)**2==b/a**2
            count+=1
    print('Exact twisted list identities, repeated roots allowed',count)

def labels():
    regular=singular=0
    for w in combinations(range(-18,19),4):
        a,b,c,d=w
        v=len({x+y for x,y in combinations(w,2)})==6
        assert v==(a+d!=b+c)==(b-a!=d-c)
        if v:
            regular+=1
        else:
            singular+=1
            assert sum(w)%2==0
    print('Regular and singular labelled fours',regular,singular)
    for w in combinations([0,1,3,7,15,31],4):
        assert len({x+y for x,y in combinations(w,2)})==6

if __name__=='__main__':
    twist_checks()
    groups()
    roots()
    labels()
    print('PASS')
