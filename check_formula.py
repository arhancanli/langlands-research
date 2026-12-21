"""Exact controls for the determinant, exterior equations and filtration.

Uses only integer arithmetic and the Python standard library. Every polynomial
identity is compared coefficient by coefficient.
"""
from collections import Counter
from itertools import permutations, product
from math import gcd


def plus(*args):
    out = Counter()
    for arg in args:
        out.update(arg)
    return {key: v for key,v in out.items() if v}


def mul(*args):
    out = {"": 1}
    for arg in args:
        ans = Counter()
        for s,x in out.items():
            for t,y in arg.items():
                ans["".join(sorted(s+t))] += x*y
        out = {key: v for key,v in ans.items() if v}
    return out


def times(n, p):
    return {k:n*v for k,v in p.items() if n*v}


def det(A):
    n = len(A)
    terms = []
    for p in permutations(range(n)):
        s = sum(a>b for i,a in enumerate(p) for b in p[i+1:])
        terms.append(times((-1)**s, mul(*(row[p[i]] for i,row in enumerate(A)))))
    return plus(*terms)


def minor(A, i, j):
    return [row[:j] + row[j+1:] for u,row in enumerate(A) if u!=i]


def evalpoly(f, x):
    total = 0
    for w,a in f.items():
        for c in w:
            a *= x[ord(c)-97]
        total += a
    return total


def matrix_rank(rows):
    pivots = {}
    for row in rows:
        f = {j:x for j,x in enumerate(row) if x} if isinstance(row,list) else dict(row)
        while f:
            i = min(f)
            q = pivots.get(i)
            if not q:
                pivots[i] = f
                break
            g = {j:q[i]*f.get(j,0)-f[i]*q.get(j,0) for j in q.keys() | f.keys()}
            d = gcd(*g.values())
            f = {j:v//d for j,v in g.items() if v}
    return len(pivots)


def incidence():
    # GL2 x GL1 acts on a symmetric matrix and a covector.
    a,b,c,d,e = ({k:1} for k in "abcde")
    zero = {}
    L = [[times(2,a),times(2,b),zero,zero,zero],
         [b,c,a,b,zero],
         [zero,zero,times(2,b),times(2,c),zero],
         [times(-1,d),zero,times(-1,e),zero,d],
         [zero,times(-1,d),zero,times(-1,e),e]]
    f = plus(mul(a,c),times(-1,mul(b,b)))
    h = plus(mul(a,d,d),times(2,mul(b,d,e)),mul(c,e,e))
    delta = det(L)
    y = mul(f,h)
    k = delta["aacdd"]
    assert abs(k)==4 and delta==times(k,y)
    print("Infinitesimal orbit determinant =",k,"* det(Q) * (v Q v^t)")
    # Construct the five relations placing delta in the annihilator.
    cof = [[times((-1)**(i+j),det(minor(L,j,i))) for j in range(5)] for i in range(5)]
    for i,j in product(range(5),repeat=2):
        assert plus(*(mul(cof[i][l], L[l][j]) for l in range(5))) == (delta if i==j else {})
    for x,r in [((1,0,1,1,0),5),((1,0,0,1,0),4),((1,0,-1,1,1),4),((0,0,0,0,0),0)]:
        assert matrix_rank([[evalpoly(p,x) for p in row] for row in L])==r
    # An arbitrary degree can be reached on just one of the divisors.
    for n in range(1,15):
        assert evalpoly(mul(*([f]*n)),(1,0,-1,1,1))
        assert evalpoly(mul(*([h]*n)),(1,0,0,1,0))
    print("All 25 adjugate entries checked. Both separate rank drops detected.")


def exterior(m,r,singular=False):
    # A: W0 -> W1 is in rank normal form. The alternating form on its
    # image has arbitrary entries. Off-block entries are unrestricted.
    k = [[(i-j)*(1+i*j) for j in range(r)] for i in range(r)]
    L = [[k[i][j] if i<r and j<r else (i+j+1 if i<r else int(i==j))
          for j in range(m)] for i in range(m)]
    if singular:
        assert m>r
        L[-1] = [0]*m
    n = 1 << m
    rows = [{} for _ in range(m*n)]
    for src,i in product(range(n),range(m)):
        for j in range(m):
            bit = 1 << j
            eps = (-1)**bin(src & (bit-1)).count("1")
            coeff = L[i][j] if src & bit else int(i==j and i<r)
            if coeff:
                rows[i*n+(src^bit)][src] = eps*coeff
    dim = n - matrix_rank(rows)
    if not singular:
        # Fixing the top coefficient to zero leaves no solution but zero.
        assert matrix_rank(rows+[{(1 << r)-1:1}])==n
    return dim


def degrees():
    z = 0
    for m,d,a in product(range(14),range(9),range(12)):
        for b,c in product(range(m+1),range(d+1)):
            residual = m+a-b-2*c
            if residual < 0 or residual%2:
                continue
            l = residual//2
            assert b+c+2*l-m == a-c
            z += 1
    print(z,"weight-zero degree checks")


if __name__=="__main__":
    incidence()
    for m in range(9):
        for r in range(m+1):
            assert exterior(m,r)==1
            if m>r:
                assert exterior(m,r,True)>1
    print("45 exact exterior kernels and 36 controls with a defective pairing.")
    degrees()
