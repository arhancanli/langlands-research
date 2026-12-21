"""Several blocks. Exact generating series for quaternion and quadratic labels."""
from collections import Counter
from itertools import product
from math import comb
from pathlib import Path
from runpy import run_path

Q = run_path(str(Path(__file__).with_name('check_quaternion.py')))


def row_masks(p, roots):
    # The even subsets modulo complements have a unique representative
    # missing the sixth point, determined by its first four bits.
    def bits(subset):
        val = sum(1 << roots.index(i) for i in subset)
        if val & 32:
            val ^= 63
        return val & 15
    k = Q['Field'](p, Q['Field'](p))
    rows = []
    histogram = Counter()
    for M in Q['matchings'](roots):
        A, B, C = M
        plane = (0, bits(A), bits(B), bits(C))
        assert len(set(plane)) == 4 and plane[1] ^ plane[2] == plane[3]
        reps = (0, bits((A[0], B[0])), bits((A[0], C[0])), bits((B[0], C[0])))
        assert {a ^ b for a in plane for b in reps} == set(range(16))
        _, v = Q['traces'](k, roots, M)
        # A uniform change of arithmetic sign within each matching aligns
        # all maximal trace entries. Other traces are handled by the
        # characteristic polynomials in the quaternion calculation.
        assert not (4*p in v and -4*p in v)
        maxima = [reps[i] for i in range(4) if abs(v[i]) == 4*p]
        histogram[len(maxima)] += 1
        for rep in reps:
            rows.append(sum(1 << (rep ^ a ^ b) for a in maxima for b in plane))
    assert len(rows) == 60
    z = sum(i*h for i,h in histogram.items())
    for j in range(16):
        assert sum(bool(row & (1 << j)) for row in rows) == z
    return rows, histogram, z


def polynomial(rows):
    n = 1 << 16
    # Number of rows contained in each column subset.
    f = [0] * n
    for row in rows:
        f[row] += 1
    for j in range(16):
        a = 1 << j
        for i in range(n):
            if i & a:
                f[i] += f[i-a]
    q = [0] * 77
    by_size = Counter((bin(i).count('1'), k) for i,k in enumerate(f))
    for (d,k),m in by_size.items():
        for i in range(k+d+1):
            q[16-d+i] += m * (-1)**(16-d) * comb(k+d,i)
    assert min(q) >= 0 and q[0] == q[-1] == 1
    # Independent forward recurrence on exact unions. Evaluate at two
    # integers, one much larger than any coefficient (Kronecker encoding).
    for x in (1, 1 << 78):
        states = {0: 1}
        for row in rows:
            nxt = dict(states)
            for u, val in states.items():
                nxt[u | row] = nxt.get(u | row,0) + val*x
            states = nxt
        val = sum(c * (1+x)**bin(u).count('1') for u,c in states.items())
        assert val == sum(c * x**a for a,c in enumerate(q))
    ans = [0]*153
    for i, x in enumerate(q):
        for j, y in enumerate(q):
            ans[i+j] += x*y
    assert ans[0] == 1 and ans[1] == 120 and ans[-1] == 1
    return ans


def families():
    for p, roots in [(7,(1,2,3,4,5,6)),(13,(1,3,4,9,10,12)),
                     (17,(0,8,9,11,14,16)),(41,(0,6,20,26,27,40))]:
        rows, h, z = row_masks(p, roots)
        v = polynomial(rows)
        nt = [a - (comb(120,i) if i <= 120 else 0) for i,a in enumerate(v)]
        single = 32 * (comb(120,2) - comb(120-z,2))
        double = 8 * sum(c * comb(4*m,2) for m,c in h.items())
        assert nt[2] == z*32 and nt[3] == single + double
        assert min(nt[2:]) > 0
        print(f"p={p}  histogram={[h[i] for i in range(5)]}  zeros={z}")
        print(f"SO5={nt[2]}, SO7={single}+{double}={nt[3]}, SO9={nt[4]}")
        print(f"SO153={nt[76]}, SO303={nt[151]}, SO305={nt[152]}")
        print(f"All ranks combined: {sum(nt)} non-tempered parameters")
        print("Counts by n=2,...,152:")
        print(" ".join(str(a) for a in nt[2:]))

def neighbor():
    # Direct test of all possible weights against an outermost label.
    tests = 0
    for d,e in product(range(2,90),range(1,90)):
        h = d-1
        for k in range(1-e,e,2):
            if h+k == -1 or -h+k == -1:
                assert d % 2 != e % 2 and e >= d-1
            if abs(k) < h:
                assert h+k not in (0,-2) and -h+k != 0
            tests += 1
        assert (h-1 in range(1-e,e,2)) == (d % 2 != e % 2 and e >= d-1)
    costs = [min(d*(1+d%2)+e*(1+e%2) for e in range(d-1,d)) for d in range(3,90)]
    assert min(costs)==8
    print(f"Outermost test on {tests} weights. Minimum cost with D >= 3 is 8.")


if __name__ == "__main__":
    neighbor()
    families()
