"""Independent verification of the four genus-two tables.

Interpolate norms by signed roots and linear algebra. Count rational lifts on
the full cover and its central quotient. Vanishing values are resolved using
local power series instead of alternative generators.
"""
from collections import Counter
from itertools import combinations, product


def compute(p, roots, expected):
    q = p*p
    d = next(x for x in range(2,p) if pow(x,(p-1)//2,p) == p-1)

    def add(a,b):
        return ((a+b) % p)+p*((a//p+b//p) % p)

    def neg(a):
        return (-a) % p+p*((-(a//p)) % p)

    def sub(a,b):
        return add(a,neg(b))

    def mul(a,b):
        u,v = a % p,a//p
        w,z = b % p,b//p
        return (u*w+d*v*z) % p+p*((u*z+v*w) % p)

    def inv(a):
        u,v = a % p,a//p
        return mul(u+p*((-v)%p),pow(u*u-d*v*v,-1,p))

    def times(xs):
        r = 1
        for x in xs:
            r = mul(r,x)
        return r

    squares = {mul(x,x):x for x in range(q)}
    assert len(squares) == (q+1)//2
    i = squares[p-1]

    def pair_eval(P,x):
        return times(sub(x,j) for j in P)

    def values(c,x):
        y = 0
        for v in reversed(c):
            y = add(mul(y,x),v)
        return y

    def norm_formula(P,T):
        # f(x) - sqrt(P(x)) g(x) = 0 at x in T.
        # There are len(T)+1 unknown coefficients. Normalize after solving.
        k = len(T)//2
        rows = []
        for x in T:
            z = neg(squares[pair_eval(P,x)])
            rows.append([pow(x,j,p) for j in range(k+1)]+[mul(z,pow(x,j,p)) for j in range(k)])
        n = len(T)
        piv = []
        for j in range(n+1):
            v = len(piv)
            w = next((s for s in range(v,n) if rows[s][j]),None)
            if w is None:
                continue
            rows[v],rows[w] = rows[w],rows[v]
            scale = inv(rows[v][j])
            rows[v] = [mul(x,scale) for x in rows[v]]
            for s in range(n):
                if s != v:
                    rows[s] = [sub(b,mul(rows[s][j],a)) for a,b in zip(rows[v],rows[s])]
            piv.append(j)
        assert len(piv)==n
        free, = set(range(n+1))-set(piv)
        h = [1]*(n+1)
        for j,r in zip(piv,rows):
            h[j] = neg(r[free])
        c = inv(squares[sub(mul(h[k],h[k]),mul(h[-1],h[-1]))])
        f = [mul(c,y) for y in h[:k+1]]
        g = [mul(c,y) for y in h[k+1:]]
        for x in range(n+1):
            a,b = values(f,x),values(g,x)
            assert sub(mul(a,a),mul(pair_eval(P,x),mul(b,b))) == pair_eval(T,x)
        return f,g

    # A local parameter is chosen on the base curve; use 12 terms only when
    # a radicand vanishes. Even order is tested, not imposed.
    def unit_at_zero(t,A,B,C,f,g,e,signs):
        length = 12
        def const(a):
            return [a]+[0]*(length-1)

        def plus(x,y):
            return [add(a,b) for a,b in zip(x,y)]

        def scale(x,s):
            return [mul(v,s) for v in x]

        def dot(x,y,j):
            s = 0
            for k in range(j+1):
                s = add(s,mul(x[k],y[j-k]))
            return s

        def times_series(x,y):
            return [dot(x,y,j) for j in range(length)]

        def root(x,eps):
            v = next(j for j,a in enumerate(x) if a)
            assert v in (0,2)
            x = x[v:]+[0]*v
            a = squares[x[0]]
            if eps:
                a = neg(a)
            y = const(a)
            c = inv(add(a,a))
            for j in range(1,length-v):
                y[j] = mul(sub(x[j],dot(y,y,j)),c)
            return ([0]*(v//2)+y)[:length]

        X = const(1 if t is None else t)
        S = const(1)
        if t is None:
            S = const(0)
            S[1] = 1
        elif t in roots:
            X[2] = inv(pair_eval([x for x in roots if x != t],t))
        else:
            X[1] = 1
        lin = {x:plus(X,scale(S,neg(x))) for x in roots}
        a,b,c = [root(times_series(lin[x],lin[y]),eps) for (x,y),eps in zip((A,B,C),signs)]
        F = plus(plus(scale(X,f[1]),scale(S,f[0])),scale(a,g[0]))
        H = plus(times_series(a,b),times_series(scale(c,i),plus(scale(X,e[1]),scale(S,e[0]))))
        y = times_series(lin[roots[0]],times_series(F,H))
        r = next(j for j,a in enumerate(y) if a)
        assert r%2 == 0 and r < 9
        return y[r]

    pn = Counter()
    matches = set()
    total = 0
    for A in combinations(roots,2):
        for B in combinations(sorted(set(roots)-set(A)),2):
            C = tuple(sorted(set(roots)-set(A)-set(B)))
            if not A < B < C:
                continue
            matches.add((A,B,C))
            f,g = norm_formula(A,B)
            _,e = norm_formula(C,A+B)
            D = [(),(A[1],B[1]),(A[1],C[1]),(B[1],C[1])]
            Z = 0
            Y = [0]*4
            for t in list(range(q))+[None]:
                at_inf = t is None
                a,b,c = [(1 if at_inf else pair_eval(P,t)) for P in (A,B,C)]
                if not all(x in squares for x in (a,b,c)):
                    continue
                diff = {x:1 if at_inf else sub(t,x) for x in roots}
                if t in roots:
                    diff[t] = inv(times(v for j,v in diff.items() if j!=t))
                twists = [times(diff[x] for x in R) for R in D]
                vals = [squares[x] for x in (a,b,c)]
                for signs in product(*[(False,True) if v else (False,) for v in vals]):
                    Z += 1
                    x,y,z = [neg(v) if eps else v for eps,v in zip(signs,vals)]
                    F = add(f[1] if at_inf else values(f,t),mul(x,g[0]))
                    H = add(mul(x,y),times([i,z,e[1] if at_inf else values(e,t)]))
                    rad = times([diff[roots[0]],F,H])
                    if not rad:
                        rad = unit_at_zero(t,A,B,C,f,g,e,signs)
                    assert rad
                    for j,tw in enumerate(twists):
                        Y[j] += 2*int(mul(rad,tw) in squares)
            for y in Y:
                assert (Z-y)%2 == 0
                pn[abs((Z-y)//2)] += 1
                total += 1
    assert len(matches)==15 and total==60
    assert pn == Counter(expected), (p,pn)
    print(f"p={p} verified by counting lifts {sorted(pn.items())}, maximal {pn[4*p]}")


if __name__ == "__main__":
    compute(7,(1,2,3,4,5,6),{0:32,4:9,12:6,20:6,28:7})
    compute(13,(1,3,4,9,10,12),{12:12,20:16,44:12,52:20})
    compute(17,(0,8,9,11,14,16),{4:16,60:18,68:26})
    compute(41,(0,6,20,26,27,40),{36:24,92:8,164:28})
