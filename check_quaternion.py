"""Quadratic character sums for unramified quaternion systems on sextics.
Only tiny finite fields are used. All arithmetic and comparisons are exact.
"""
from collections import Counter


class Field:
    def __init__(self, p, lower=None):
        self.base = lower
        self.p = p
        if lower is None:
            self.q = p
            self.add = lambda x,y: (x+y) % p
            self.mul = lambda x,y: (x*y) % p
            self.neg = lambda x: (-x) % p
        else:
            k = lower.q
            self.q = k*k
            plus = [[lower.add(x,y) for y in range(k)] for x in range(k)]
            times = [[lower.mul(x,y) for y in range(k)] for x in range(k)]
            minus = [lower.neg(x) for x in range(k)]
            ns = next(x for x in range(k) if lower.sign[x] == -1)
            scaled = times[ns]

            def mul(x,y):
                b,a = divmod(x,k)
                d,c = divmod(y,k)
                return plus[times[a][c]][scaled[times[b][d]]]+k*plus[times[a][d]][times[b][c]]

            def add(x,y):
                b,a = divmod(x,k)
                d,c = divmod(y,k)
                return plus[a][c]+k*plus[b][d]

            self.add = add
            self.mul = mul
            self.neg = lambda x: minus[x % k]+k*minus[x//k]
        self.sqrt = {self.mul(x,x):x for x in reversed(range(self.q))}
        assert len(self.sqrt) == (self.q+1)//2
        self.sign = [1 if x in self.sqrt else -1 for x in range(self.q)]
        self.sign[0] = 0
        self.inv = [self.power(x,self.q-2) for x in range(self.q)]
        assert all(self.mul(x,self.inv[x])==1 for x in range(1,self.q))

    def power(self,x,n):
        y = 1
        while n:
            if n % 2:
                y = self.mul(x,y)
            n //= 2
            x = self.mul(x,x)
        return y

    def div(self,x,y):
        assert y
        return self.mul(x,self.inv[y])

    def sub(self,x,y):
        return self.add(x,self.neg(y))

    def product(self,seq):
        z = 1
        for x in seq:
            z = self.mul(z,x)
        return z


def factors(K, pair, roots):
    """f+g sqrt(A) of norm the product over roots.
    Multiply the linear factors in r=sqrt(A)/(t-a) and divide out a
    constant. Return an evaluator of polynomial coefficients f(t),g(t).
    """
    a,b = pair
    assert len(roots) in (2,4)
    sub, m, add = K.sub, K.mul, K.add
    c = [1]
    scale = 1
    for x in roots:
        v = K.div(sub(x,b),sub(x,a))
        s = K.sqrt[v]
        scale = m(scale,K.sqrt[sub(1,v)])
        c = [sub(z,m(s,w)) for z,w in zip([0]+c,c+[0])]
    coeff = [K.div(e,scale) for e in c]
    if len(roots)==2:
        def norm(t):
            u,v = (1,1) if t is None else (sub(t,a),sub(t,b))
            return add(m(coeff[0],u),m(coeff[2],v)),coeff[1]
    else:
        def norm(t):
            u,v = (1,1) if t is None else (sub(t,a),sub(t,b))
            return (add(add(m(coeff[0],m(u,u)),m(coeff[2],m(u,v))),m(coeff[4],m(v,v))),
                    add(m(coeff[1],u),m(coeff[3],v)))
    return norm


def matchings(L):
    if not L:
        yield ()
        return
    for j in range(1,len(L)):
        for M in matchings(L[1:j]+L[j+1:]):
            yield ((L[0],L[j]),)+M


def traces(K, roots, ABC):
    A,B,C = ABC
    f = factors(K,A,B)
    e = factors(K,C,A+B)
    i = K.sqrt[K.neg(1)]
    m,add,sub,sign = K.mul,K.add,K.sub,K.sign
    # Rational branch points are indexed by their t-coordinate. At infinity
    # normalized t-a has leading coefficient one.
    twists = [(), (A[0],B[0]),(A[0],C[0]),(B[0],C[0])]
    trace = [0]*4
    count = 0
    for t in [None]+list(range(K.q)):
        diff = {v: 1 if t is None else sub(t,v) for v in roots}
        a,b,c = (m(diff[u],diff[v]) for u,v in ABC)
        d = m(a,m(b,c))
        if sign[d] == -1:
            continue
        count += 1+sign[d]
        if min(sign[a],sign[b],sign[c]) == -1:
            continue
        u,v,w = K.sqrt[a],K.sqrt[b],K.sqrt[c]
        f0,f1 = f(t)
        e0,e1 = e(t)
        assert sub(m(f0,f0),m(a,m(f1,f1)))==b
        assert sub(m(e0,e0),m(c,m(e1,e1)))==m(a,b)
        F = add(f0,m(u,f1))
        if not F:
            u = K.neg(u)
            F = add(f0,m(u,f1))
        assert F
        if t in roots:
            diff[t] = K.inv[K.product(y for x,y in diff.items() if x != t)]
        # Both rational points of X above a generic t. For a branch point
        # the two choices belong to the same fiber, so count just one.
        def value(x):
            H = add(m(u,v),m(i,m(e1,x)))
            if not H:
                H = sub(m(u,v),m(i,m(e1,x)))
            assert H
            return 2*sign[K.product([diff[roots[0]],F,H])]
        total = value(w)
        if d:
            total += value(K.neg(w))
        else:
            assert total == value(K.neg(w))
        for j,pair in enumerate(twists):
            trace[j] -= total*sign[K.product(diff[x] for x in pair)]
    return count,trace


class Extension:
    """Array arithmetic in the quadratic extension of K=F_(p^2)."""
    def __init__(self,K):
        import numpy as np
        self.np = np
        p,q = K.p,K.q
        self.q = q
        self.K = K
        d = next(j for j in range(p) if K.base.sign[j] < 0)
        self.ns = next(j for j in range(q) if K.sign[j] < 0)
        self.neg = np.array([K.neg(x) for x in range(q)],dtype=np.int32)
        v,u = np.divmod(np.arange(q,dtype=np.int32),p)
        self.A = (u[:,None]+u)%p+p*((v[:,None]+v)%p)
        self.M = (u[:,None]*u+d*v[:,None]*v)%p+p*((v[:,None]*u+u[:,None]*v)%p)
        R = np.full(q*q,-1,dtype=np.int32)
        for start in range(0,q*q,100000):
            z = np.arange(start,min(start+100000,q*q),dtype=np.int32)
            R[self.mul(z,z)] = z
        assert np.count_nonzero(R>=0)==(q*q+1)//2
        self.R = R
        self.sign = np.where(R>=0,1,-1).astype(np.int32)
        self.sign[0] = 0

    def mul(self,x,y):
        A,M,q = self.A,self.M,self.q
        b,a = self.np.divmod(x,q)
        d,c = self.np.divmod(y,q)
        return A[M[a,c],M[self.ns,M[b,d]]]+q*A[M[a,d],M[b,c]]

    def add(self,x,y):
        A,q = self.A,self.q
        b,a = self.np.divmod(x,q)
        d,c = self.np.divmod(y,q)
        return A[a,c]+q*A[b,d]

    def sub(self,x,y):
        b,a = self.np.divmod(y,self.q)
        return self.add(x,self.neg[a]+self.q*self.neg[b])

    def all_traces(self,roots):
        np,K,R,sign = self.np,self.K,self.R,self.sign
        add,mul,sub = self.add,self.mul,self.sub
        matches = list(matchings(tuple(roots)))
        out = {M:np.zeros(4,dtype=np.int64) for M in matches}
        i = K.sqrt[K.neg(1)]
        for start in range(0,self.q*self.q+1,100000):
            x = np.arange(start,min(start+100000,self.q*self.q+1),dtype=np.int32)
            inf = x==self.q*self.q
            x[inf] = 0
            diff = {u:np.where(inf,1,sub(x,u)) for u in roots}
            pairs = {(a,b):R[mul(diff[a],diff[b])] for j,a in enumerate(roots) for b in roots[j+1:]}
            for M in matches:
                A,B,C = M
                good = (pairs[A]>=0)&(pairs[B]>=0)&(pairs[C]>=0)
                if not good.any():
                    continue
                u,v,w = (pairs[P][good] for P in M)
                t = x[good]
                top = inf[good]
                # Recover coefficients of the two affine-linear terms.
                f,e = factors(K,A,B),factors(K,C,A+B)
                F0 = add(mul(f(None)[0],t),np.where(top,f(None)[0],f(0)[0]))
                F1 = mul(f(0)[1],u)
                F = add(F0,F1)
                F = np.where(F==0,sub(F0,F1),F)
                E1 = add(mul(e(None)[1],t),np.where(top,e(None)[1],e(0)[1]))
                H0,H1 = mul(u,v),mul(i,mul(w,E1))
                H = add(H0,H1)
                H = np.where(H==0,sub(H0,H1),H)
                assert (F!=0).all() and (H!=0).all()
                # Every finite root is in the prime field. At a branch
                # its replacement unit is a nonzero prime-field element.
                def char(j):
                    y = diff[j][good]
                    return np.where(y,sign[y],1)
                W = np.where((u==0)|(v==0)|(w==0),-2,-4)*sign[F]*sign[H]*char(roots[0])
                a,b,c = char(A[0]),char(B[0]),char(C[0])
                for j,wt in enumerate((1,a*b,a*c,b*c)):
                    out[M][j] += np.sum(W*wt,dtype=np.int64)
        return {M:list(map(int,v)) for M,v in out.items()}


def enumerate_lines(p,roots,expected):
    K = Field(p,Field(p))
    pairs = Extension(K).all_traces(roots)
    KK = Field(p,K) if p in (7,13) else None
    counts = Counter()
    classes = Counter()
    combined = Counter()
    n = 0
    for M in matchings(tuple(roots)):
        n += 1
        x,r = traces(K,roots,M)
        counts.update(abs(a) for a in r)
        s = pairs[M]
        if KK is not None:
            xx,scalar = traces(KK,roots,M)
            assert s == scalar
        for a,b in zip(r,s):
            assert abs(a)<=4*p and abs(b)<=4*p*p
            # In dimension four normalized determinant -1 would force
            # the second coefficient to vanish by anti-reciprocity.
            assert a*a != b
            h = (a*a-b)//2
            assert 2*h == a*a-b
            # Nonmaximal cases have no normalized roots of unity.
            if a:
                assert 4*h == 8*p*p+a*a
                assert abs(a) == 4*p or a % (2*p)
            else:
                assert h % (p*p)
            # Contributions at +p and -p, and multiplicities.
            def multiplicity(t):
                if 2*p*p-2*t*p+h:
                    return 0
                return 4 if t == 4*p else 2
            z = (multiplicity(a),multiplicity(-a))
            combined.update(z)
            classes[(abs(a),b,h)]+=1
    assert n==15
    assert counts == Counter(expected)
    print(f"p={p}, roots={roots}, #X(q)={x}, maximal {counts[4*p]}, {sorted(counts.items())}")
    assert combined == Counter({0:120-counts[4*p],4:counts[4*p]})
    if KK is not None:
        print(f"  #X(q^2)={xx}")
    print("  (|trace|,trace of square,second coefficient):",sorted(classes.items()))
    print("  Orders over q:",sorted(combined.items()))
    return classes,combined


if __name__=="__main__":
    enumerate_lines(7,(1,2,3,4,5,6),{0:32,4:9,12:6,20:6,28:7})
    enumerate_lines(13,(1,3,4,9,10,12),{12:12,20:16,44:12,52:20})
    enumerate_lines(17,(0,8,9,11,14,16),{4:16,60:18,68:26})
    enumerate_lines(41,(0,6,20,26,27,40),{36:24,92:8,164:28})
