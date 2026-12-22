"""Independent exact computations for the unramified realization draft."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial


@lru_cache(None)
def monomials(weights, deg):
    if deg < 0:
        return ()
    if not weights:
        return ((),) if deg == 0 else ()
    w = weights[0]
    return tuple((n,)+m for n in range(deg//w+1)
                 for m in monomials(weights[1:], deg-n*w))


def sparse_rank(rows):
    """Rational row reduction without an a priori pivot set."""
    pivots = {}
    for row in rows:
        row = {k: Q(v) for k, v in row.items() if v}
        while row:
            j = min(row)
            c = row[j]
            if j not in pivots:
                pivots[j] = {k: v/c for k,v in row.items()}
                break
            for k,x in pivots[j].items():
                val = row.get(k,0)-c*x
                if val:
                    row[k] = val
                else:
                    row.pop(k, None)
    return len(pivots)


def factor_dimensions(n, r):
    # P and B monic, deg P = r and deg B = n-r. Impose PB=T^n.
    wts = tuple(range(1,r+1)) + tuple(range(1,n-r+1))
    rel = []
    for j in range(1,n+1):
        terms = []
        for i in range(max(0,j-(n-r)), min(j,r)+1):
            m = [0]*n
            if i:
                m[i-1] += 1
            if i != j:
                m[r+j-i-1] += 1
            terms.append(tuple(m))
        rel.append(terms)

    def rows(deg):
        for j, terms in enumerate(rel,1):
            for w in monomials(wts,deg-j):
                yield Counter(tuple(x+y for x,y in zip(w,t)) for t in terms)

    # As many consecutive zeros as the largest weight prove termination.
    return [len(monomials(wts,d))-sparse_rank(rows(d))
            for d in range(r*(n-r)+1+max(wts))]


def fibers():
    cases = 0
    for n in range(1,8):
        sizes = []
        for r in range(n+1):
            dims = factor_dimensions(n,r)
            h = r*(n-r)
            assert all(x == 0 for x in dims[h+1:])
            assert dims[:h+1] == dims[:h+1][::-1]
            sizes.append(sum(dims))
            assert sizes[-1] == comb(n,r)
            cases += 1
        assert sum(sizes) == 2**n
        print("  multiplicity", n, "lengths", sizes)
    assert factor_dimensions(2,1) == [1,1,0]
    print("Polynomial factorization fibers", cases, "verified by exact relation ranks")


def mat(n, f):
    return [[Q(f(i,j)) for j in range(n)] for i in range(n)]


def scale(t, A):
    return [[t*x for x in row] for row in A]


def add(A, B, sign=1):
    return [[x+sign*y for x,y in zip(u,v)] for u,v in zip(A,B)]


def mul(A, B):
    cols = tuple(zip(*B))
    return [[sum(x*y for x,y in zip(row,col)) for col in cols] for row in A]


def bracket(A, B):
    return add(mul(A,B),mul(B,A),-1)


def nil_exp(A):
    n = len(A)
    P = E = mat(n,lambda i,j:i==j)
    for j in range(1,n):
        P = mul(P,A)
        E = add(E,scale(Q(1,factorial(j)),P))
    assert mul(P,A) == mat(n,lambda i,j:0)
    return E


def act(A,B):
    return mul(mul(nil_exp(A),B),nil_exp(scale(-1,A)))


def triples():
    count = 0
    for n in range(2,8):
        e = mat(n,lambda i,j:j if j==i+1 else 0)
        h = mat(n,lambda i,j:n-1-2*i if i==j else 0)
        f = mat(n,lambda i,j:n-1-j if i==j+1 else 0)
        assert bracket(e,f) == h and bracket(h,e) == scale(2,e)
        for c in (1, -2, Q(3,5)):
            z = mat(n,lambda i,j:0)
            p = e
            for i in range(1,n):
                z = add(z,scale(c**i,p))
                p = mul(p,e)
            target_h = act(z,h)
            target_f = act(z,f)
            current_h, current_f = h, f
            for j in range(1,n):
                delta = add(target_h,current_h,-1)
                # Weight 2j for the original h. Correct lower weights first.
                y = mat(n,lambda a,b:-delta[a][b]/(2*j) if b-a == j else 0)
                if not any(map(any,y)):
                    continue
                assert act(y,e) == e
                current_h, current_f = act(y,current_h), act(y,current_f)
                count += 1
            assert (current_h,current_f) == (target_h,target_f)
            assert bracket(e,current_f) == current_h
            assert bracket(current_h,current_f) == scale(-2,current_f)
            t = Q(3)
            gen = act(z,mat(n,lambda i,j:t**(n-1-2*i) if i==j else 0))
            assert mul(gen,e) == scale(t*t,mul(e,gen))
            assert mul(gen,current_f) == scale(t**(-2),mul(current_f,gen))
    print("Adapted triples", count, "successive positive weight corrections")


def jets():
    # A=k[t], vacuum t^h. Test the normalized quotient t^(-h)
    # in k[eps]/eps^n at nonzero t0.
    cases = 0
    for h in range(1,11):
        for t0 in (Q(-2),Q(3,5),Q(1)):
            for n in range(1,11):
                pos = [comb(h,j)*t0**(h-j) for j in range(n)]
                neg = [(-1)**j*comb(h+j-1,j)*t0**(-h-j) for j in range(n)]
                assert [sum(pos[i]*neg[j-i] for i in range(j+1))
                        for j in range(n)] == [1]+[0]*(n-1)
                cases += 1
    print("Normalized truncated families", cases, "verified")


def extensions():
    # k[t] acting at t=0. Unsplit vacuum t inside k[t] and
    # split vacuum (1,0) inside k[t] + k[t]/t. Reduce modulo t^n.
    for n in range(2,20):
        for split in (False, True):
            size = n+int(split)
            relations = [{i: 1} for i in range(1,n)]
            vac = {0 if split else 1: 1}
            fiber = size-sparse_rank(relations)
            invisible = size-sparse_rank(relations+[vac])
            assert fiber == 1+int(split) and invisible == 1
    print("Split and nonsplit filtered modules have different dimensions")
    print("  Both have a nonzero eigenfunctional with zero vacuum coefficient")


if __name__ == "__main__":
    fibers()
    triples()
    jets()
    extensions()
    print("PASS. Examples only.")
