"""Exact finite tests for the rank-six local arguments. Python standard library."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from fractions import Fraction as F
from math import prod

def exterior(a, k):
    return sorted(prod(t) for t in combinations(a, k))

def tensor(a, b):
    return sorted(x*y for x in a for y in b)

def choose_tests():
    # Repeated positions are allowed. Logarithms in additive coordinates,
    # phases in Z/3. The six entries need not be reciprocal in this test.
    count = 0
    for a in combinations_with_replacement(range(-2, 3), 6):
        if sum(a):
            continue
        for phases in product(range(3), repeat=5):
            values = list(zip(a, (0,) + phases))
            triples = []
            for t in combinations(range(6), 3):
                l = tuple(sorted(values[i] for i in t))
                d = (sum(x for x, _ in l), sum(z for _, z in l) % 3)
                if d[0] == 0 and 2*d[1] % 3 == sum(phases) % 3:
                    rem = tuple(sorted(values[i] for i in range(6) if i not in t))
                    triples.append(tuple(sorted([l,rem])))
            if triples:
                assert len(set(triples)) == 1
                count += 1
    print('Equal-product configurations including repetitions', count)
    # The assertion need not hold for quadruples.
    l = [-4,-3,-2,-1,1,2,3,4]
    assert len({tuple(t) for t in combinations(l,4) if sum(t)==0}) > 2

def size_tests():
    n, m = 0, 0
    for t in combinations_with_replacement(product(range(6),range(3)), 3):
        a = [z for w,c in t for z in [(w,c),(-w,c)]]
        for k in (2,3):
            d = defaultdict(set)
            for l in combinations(a,k):
                weight = sum(x for x,_ in l)
                if weight < 6:
                    continue
                d[weight,sum(c for _,c in l)%3].add(tuple(sorted(l)))
            assert all(len(v)==1 for v in d.values())
            if k==2:
                n += len(d)
            else:
                m += len(d)
    print('Large determinant classes in pairs and triples', n, m)
    # Relax the strict bound. Multiple choices are possible.
    vals = [-6,6,0,0,0,0]
    phases = [0,0,0,1,2,0]
    v = list(zip(vals,phases))
    s = {tuple(sorted(l)) for l in combinations(v,3)
         if sum(x for x,c in l)==6 and sum(c for x,c in l)%3==0}
    assert len(s)>1

def positive_tests():
    total = 0
    for j in (2,3):
        for a in combinations_with_replacement([s*F(2)**i for s in [-1,1] for i in range(-2,3)],j):
            b = [1/x for x in a]
            det = prod(a)
            for k in range(1,6):
                lhs = sum((x/det)**k for x in exterior(list(a)+b,j))
                rhs = 1+det**(-2*k)+sum(x**k for x in b)**2
                if j==3:
                    rhs += det**(-2*k)*sum(x**k for x in a)**2
                assert lhs == rhs and rhs>=1
                total += 1
    for p in product([1,2,4],repeat=7):
        h=[F(1)]
        for n in range(len(p)):
            h.append(sum(h[j]*p[n-j] for j in range(n+1))/(n+1))
        assert min(h)>=1
    print('Exact powered square and cube identities', total)
    print('Newton recursions of length seven',3**7)

def transfer_tests():
    n = 0
    for x,y in product([F(i,j) for i in (-3,-2,1,4) for j in (1,2,5)],repeat=2):
        u = [x,1/x]
        v = [y,1/y]
        t = tensor(u,v)
        d = exterior(t,2)
        assert d==sorted([1,1,x*x,y*y,1/x**2,1/y**2])
        assert sorted([1]+exterior(d,2))==tensor(t,[1/z for z in t])
        assert exterior(d,3)==sorted(2*[a*b for a,b in combinations_with_replacement(t,2)])
        n += 1
    print('Orthogonal transfer identities',n)
    n = 0
    for a,b,c,d in product(range(-7,8),repeat=4):
        if a<b and c<d and a+b==c+d and a!=c:
            assert b-a!=d-c
            assert len({a+c,a+d,b+c,b+d})==4
            n += 1
    print('Disjoint equal-sum labelled pairs', n)

def ratio_tests():
    n = 0
    for a,z in product([F(2)**i for i in range(-6,7)],[F(3)**j for j in range(-6,7)]):
        if 1 in (a,z):
            continue
        w = tensor([1,a],[F(1),z,1/z])
        ratios = Counter(x/y for x in w for y in w)
        assert {v for v in ratios if ratios[v]==4}=={z,1/z}
        n += 1
    print('Tensor grids with generic ratios',n)
    # The genericity condition matters.
    w = tensor([1,2],[F(1),F(2),F(1,2)])
    assert Counter(x/y for x in w for y in w)[2] != 4

if __name__=='__main__':
    choose_tests()
    size_tests()
    positive_tests()
    transfer_tests()
    ratio_tests()
    print('PASS')
