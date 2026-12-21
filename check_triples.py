"""Exact branch tuples, point counts and local traces for the genus-two example."""
from itertools import permutations, product
from math import comb


def compose(x, y):
    return tuple(x[i] for i in y)


def inverse(x):
    return tuple(x.index(i) for i in range(len(x)))


def branch_test():
    identity = tuple(range(4))
    a, b, c = (1, 2, 3, 0), (1, 3, 0, 2), (0, 1, 3, 2)
    assert compose(compose(a, b), a) == c
    for S in ((a, b), (a, c)):
        full = {identity}
        for _ in range(12):
            full |= {compose(x, y) for x in full for y in S}
        assert full == set(permutations(identity))
    for g in range(2, 10002):
        m, r = divmod(2*g+6, 3)
        assert m >= 3 and m % 2 == r % 2
        assert -8+3*m+r == 2*g-2
        assert comb(m, 3) > 0
        if g < 200:
            if m % 2:
                tup = [a, b, a]+[a, inverse(a)]*((m-3)//2)+[c]
            else:
                tup = [a, inverse(a), b, inverse(b)]+[a, inverse(a)]*((m-4)//2)+[c]*r
            assert len(tup) == m+r
            res = identity
            for h in tup:
                res = compose(res, h)
            assert res == identity
    print("Branch test 10000 genera, tuple products in 198, full S4 generated")


def point_counts(p, d):
    # Only the fields F_p and F_{p^2} are used. The second coordinate
    # is the coefficient of sqrt(2), with p = 5 mod 8.
    assert p > 7 and p % 8 == 5 and d in (1, 2)
    q = p**d
    K = range(q)

    def add(x, y):
        return (x % p+y % p) % p + p*((x//p+y//p) % p)

    def mul(x, y):
        a, b = x % p, x//p
        c, e = y % p, y//p
        return (a*c+2*b*e) % p + p*((a*e+b*c) % p)

    def power(x, n):
        v = 1
        while n:
            if n & 1:
                v = mul(v, x)
            x = mul(x, x)
            n //= 2
        return v

    def sub(x, y):
        return add(x, mul(p-1, y))

    def div(x, y):
        assert y
        return mul(x, power(y, q-2))

    def lin(a, x):
        return mul(a % p, x)

    def sign(x, n):
        v = power(x, (q-1)//n)
        if v in (1, p-1):
            return 1 if v == 1 else -1
        assert not x or (n == 4 and mul(v, v) == p-1)
        return 0

    # For each t, count rational points in X and compute the trace on S.
    size, trace = {}, {}
    slope_count = sum(add(add(lin(6, mul(z, z)), lin(20, z)), 19 % p) == 0 for z in K)
    for t in K:
        m = mul(t, add(t, p-1))
        b = add(lin(180, t), 108 % p)
        size[t] = sum(add(power(y, 4), mul(m, add(lin(144, y), b))) == 0 for y in K)
    size[3] += slope_count - 1
    size[None] = 1
    assert size[0] == size[1] == 1
    # Away from the three tame points the geometric fiber is a Q8 torsor.
    # The center acts along y^2 = x^5-x. Only projectively split
    # fibers can have nonzero trace in the faithful representation.
    projected = {}
    for x in K:
        if x == 0:
            continue
        t = div(power(add(mul(x, x), 1), 2), lin(4, mul(x, x)))
        if t in (0, 1):
            continue
        projected[t] = projected.get(t, 0)+1
        v = 2*sign(add(power(x, 5), lin(-1, x)), 2)
        assert abs(v) == 2
        assert trace.setdefault(t, v) == v
    assert all(n == 4 for n in projected.values())
    # At 0,1,infinity let A and B be the leading coefficients of local
    # base parameters on C and X respectively. The normalized branches
    # over the chosen point of C satisfy (v/u)^4=B/A.
    for t, a, b in ((0, 16, 108), (1, -16, 288), (None, -1, 720)):
        trace[t] = 2*sign(div(a % p, b % p), 4)
    nX = sum(size.values())
    Tr = -sum(n*trace.get(t, 0) for t, n in size.items())
    TrC = -sum(sign(add(power(x, 5), lin(-1, x)), 2) for x in K)
    print(f"q={q} node branches={slope_count} #X={nX} tr H1(X,U)={Tr} tr H1(C)={TrC}")
    # Independent count via the hyperelliptic model from slopes at the node.
    # Solve A w^2 + B w + C = 0 for w=t-3, with A=u^4.
    P = []
    def abc(u):
        return power(u,4), add(lin(-24,power(u,3)),add(lin(144,u),180 % p)), \
            add(lin(216,power(u,2)), add(lin(720,u),684 % p))

    def disc(u):
        a,b,c = abc(u)
        return sub(power(b,2),lin(4,mul(a,c)))

    roots = [u for u in K if disc(u)==0]
    for u in K:
        a,b,c = abc(u)
        for w in K:
            if add(mul(w,add(mul(a,w),b)),c)==0:
                P.append((u,add(w,3)))
    P.append((0,None))  # w=infinity
    P.extend((None,3) for v in K if add(add(power(v,2),lin(-12,v)),108 % p)==0)
    assert len(P) == nX
    assert all(sum(t == y for u,t in P) == n for y,n in size.items())
    assert len(P) == q+1+sign(-288 % p,2)+sum(sign(disc(u),2) for u in K)
    # Count upstairs in the two regular representations.
    from collections import Counter
    fibers = Counter(power(y,2) for y in K)
    full, quartic = Counter(),Counter()
    for x in K:
        if x == 0:
            continue
        t = div(power(add(power(x,2),1),2),lin(4,power(x,2)))
        quartic[t] += 1
        full[t] += fibers[sub(power(x,5),x)]
    for t, a, b in ((0, 16, 108), (1, -16, 288), (None, -1, 720)):
        h = div(a % p, b % p)
        full[t] = 2*sum(power(x,4) == h for x in K)
        quartic[t] = 2*sum(power(x,2) == h for x in K)
    ycount = sum(full[t] for u,t in P)
    zcount = sum(quartic[t] for u,t in P)
    assert zcount-ycount == 2*Tr
    assert all(full[t]-quartic[t] == 2*trace.get(t,0) for t in size)
    print(f"  #Y={ycount} #Y/center={zcount} rational sextic roots={roots}")
    if d == 2 and p == 13:
        assert len(roots)==6 and Tr == 4*p
        # All fifteen geometric nontrivial quadratic twists. Two choices
        # of arithmetic sign. Report traces to spot any further extremes.
        from itertools import combinations
        def test(a,b,u):
            if u is None:
                return 1
            if u == a or u == b:
                return sign(prod_k(sub(u,j) for j in roots if j != u and j not in {a,b}),2)
            return sign(mul(sub(u,a),sub(u,b)),2)

        def prod_k(values):
            v = -288 % p
            for x in values:
                v = mul(v,x)
            return v

        traces = [abs(Tr)]
        for a,b in combinations(roots,2):
            assert sum(test(a,b,u) for u,t in P) % 2 == 0
            traces.append(abs(sum(test(a,b,u)*trace.get(t,0) for u,t in P)))
        assert Counter(traces)=={20:8,44:4,52:4}
        print("  Absolute twisted trace distribution", sorted(Counter(traces).items()))
    return q+1-nX, Tr, TrC


if __name__ == "__main__":
    branch_test()
    assert point_counts(13, 1)==(0,0,0)
    assert point_counts(13, 2)==(20,52,52)
