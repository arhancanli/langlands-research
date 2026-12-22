"""Exact controls for integral specialization. Python 3.9+, no packages.

These are finite consistency and failure tests. They do not verify the
arithmetic geometry or the automorphy theorems.
"""
from collections import Counter, deque
from fractions import Fraction as F
from itertools import product, permutations
from math import comb, gcd


def check_lists():
    count = 0
    for n in range(3, 76):
        k = comb(n, 2)
        for ell in (100*n*n + 1, 200*n*n + 3):
            d = 2*ell
            b = list(range(1, n)) + [ell-k]
            assert len(set(b)) == n and 0 not in b and sum(b) == ell
            diffs = Counter((x-y) % d for x in b for y in b if x != y)
            assert max(diffs.values()) < n-1
            assert sorted(-x % d for x in b) != b
            for s in (1, 3, 5, ell-2, ell+2, d-1):
                if gcd(d, s) != 1:
                    continue
                a = sorted(s*x % d for x in b)
                nums = [comb(d, 2) + n*t - sum((t-x) % d for x in a)
                        for t in a]
                assert all(t % d == 0 for t in nums)
                assert {(y-x)//d for x,y in zip(nums, nums[1:])} == {1}
                count += 1
        h = 2*(n & -n)
        assert n % h == h//2
    print("Dwork list and Hodge checks", count, "including ranks 3 through 75")


def branches():
    # Model the two signs by the matrices of determinant +/-1 over F_5.
    # This is a finite group example, not a model of the geometric sheaf.
    p = 5
    def det(x):
        a,b,c,d = x
        return (a*d-b*c) % p
    def mul(x, y):
        a,b,c,d = x
        e,f,g,h = y
        return ((a*e+b*g)%p, (a*f+b*h)%p, (c*e+d*g)%p, (c*f+d*h)%p)
    G = [g for g in product(range(p),repeat=4) if det(g) in (1,p-1)]
    n = len(G)
    idx = {g:i for i,g in enumerate(G)}
    E, U, V, S = map(idx.get, ((1,0,0,1),(1,1,0,1),(1,0,1,1),(4,0,0,1)))
    assert n == 240
    tab = [[idx[mul(g,h)] for h in G] for g in G]
    # Right diagonal p-inertia acts freely on marking pairs.
    canonical = {}
    for x in product(range(n), repeat=2):
        if x in canonical:
            continue
        y = x
        for _ in range(p):
            assert y not in canonical
            canonical[y] = x
            y = tab[y[0]][U], tab[y[1]][U]
        assert y == x
    total = len(set(canonical.values()))
    assert total == n*n//p
    base = [(U,E),(V,E),(E,U),(E,V)]
    def orbit(gens):
        initial = canonical[E,E]
        q = deque([initial])
        reached = {initial}
        while q:
            x,y = q.popleft()
            for a,b in gens:
                z = canonical[tab[a][x],tab[b][y]]
                if z not in reached:
                    reached.add(z)
                    q.append(z)
        return len(reached)
    sizes = [orbit(base), orbit(base+[(S,S)]), orbit(base+[(S,E),(E,S)])]
    assert sizes == [total//4,total//2,total]
    print("Branch orbit sizes for fixed, correlated and independent signs", sizes,
          "of", total)


def hypergeometric():
    # Toy field F_169, represented by a + bi, i^2 = -2.
    p = 13
    q = p**2
    def mul(x, y):
        a,b = x%p,x//p
        c,d = y%p,y//p
        return (a*c-2*b*d)%p + p*((a*d+b*c)%p)
    def add(x,y):
        return (x%p+y%p)%p+p*((x//p+y//p)%p)
    def power(x,k):
        y = 1
        while k:
            if k%2:
                y = mul(y,x)
            x=mul(x,x)
            k//=2
        return y
    b = [1,2,4]
    assert sum(b) == 7
    exponents = [a*((q-1)//14) for a in b]
    def character(e):
        return [0]+[power((1-x%p)%p+p*((-(x//p))%p),e)
                    for x in range(1,q)]
    def convolve(f,g):
        out = [0]*q
        for x,y in product(range(1,q),repeat=2):
            z = mul(x,y)
            out[z]=add(out[z],mul(f[x],g[y]))
        return out
    f,g,h = map(character,exponents)
    direct = convolve(convolve(f,g),h)
    coeffs = [(-1)**i * comb(exponents[0],i) * comb(exponents[1],i)
              * comb(exponents[2],i) % p for i in range(min(exponents)+1)]
    units = 0
    for x in range(2,q):
        y = 0
        for a in reversed(coeffs):
            y = add(mul(y,x),a)
        assert direct[x] == y
        units += y != 0
    assert units >= q-2-min(exponents)
    print("Direct rank-three convolution over F_169 agrees at",q-2,
          "points with", units,"nonzero reductions")


def capacity():
    # Global averaging over prolongations exposes one real pole at a time.
    # The off-diagonal bound is fixed for this arithmetic test.
    for m in range(2,27):
        loss = m*(3*m + 1)
        g = [[F(2) if i!=j else F(m) for i in range(m)] for j in range(m)]
        for i in range(m):
            g[i][i] -= F(loss,m)
        assert max(map(sum, g)) <= -1
        # Drop a pole orbit. A test supported just there defeats negativity.
        g[0][0] += F(loss,m)
        assert min(g[0]) >= 0
    print("Green matrix threshold and omitted-orbit failure in 25 dimensions")


def monodromy():
    # Compare matrices in all 6 slot orders. Pre-existing monodromy on
    # the source cannot simply be discarded.
    for d in (2,3,4):
        basis=list(product(range(d),repeat=3))
        def entry(i,j,k):
            return int(all(i[r]+(r==k)==j[r] for r in range(3)))
        for perm in permutations(range(3)):
            reorder=lambda i:tuple(i[u] for u in perm)
            for x,y in product(basis,repeat=2):
                assert entry(x,y,2)==entry(reorder(x),reorder(y),perm.index(2))
        assert any(entry(i,j,0)+entry(i,j,2)!=entry(i,j,2)
                   for i,j in product(basis,repeat=2))
    print("Monodromy permutation checks and nonzero extra-slot failure passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    check_lists()
    branches()
    hypergeometric()
    capacity()
    monodromy()
