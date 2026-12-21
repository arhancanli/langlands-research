"""Exact controls for RANK3.md. Standard library only."""
from fractions import Fraction as Q
from itertools import product


def matmul(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in zip(*b)) for row in a)


def chain(*matrices):
    out = matrices[0]
    for m in matrices[1:]:
        out = matmul(out, m)
    return out


def diag(a, b, c):
    return ((a, 0, 0), (0, b, 0), (0, 0, c))


def shear(i, j, x):
    return tuple(tuple(1 if u == v else x if (u,v) == (i,j) else 0 for v in (1,2,3)) for u in (1,2,3))


def check_matrices(c, t, x):
    w = ((0,1,0),(0,0,1),(1,0,0))
    s = ((1,0,0),(0,0,1),(0,1,0))
    m = chain(w,diag(t,1,1),shear(1,3,x),shear(1,2,1/c),shear(2,1,-c))
    z = c*x
    f = chain(shear(1,2,-z),shear(1,3,c/t),diag(-c,1,t/c),s,shear(2,3,z))
    assert m == f
    a = t/c
    g = chain(diag(-c,1,a),s,shear(2,3,z))
    k = chain(shear(2,3,1/(a*z)),diag(-c,-1/z,a*z),shear(3,2,1/z))
    assert g == k


def reduce_cyclotomic(counts, p):
    # Express a sum of p^r-th roots of unity modulo Phi_{p^r}.
    step = len(counts)//p
    return tuple(counts[i]-counts[len(counts)-step+i%step] for i in range(len(counts)-step))


def exact_sum(p, r, d, a, sign):
    modulus = p**r
    counts = [0]*modulus
    for u in range(modulus):
        if u % p:
            y = (sign*u + p**(2*r-d)*pow(a*u,-1,modulus)) % modulus
            counts[y] += 1
    return reduce_cyclotomic(counts, p)


def direct_kloosterman(p, r, a):
    # Count xy = 1/a by their differences, independently of the inverse formula.
    modulus = p**r
    counts = [0]*modulus
    for x in range(modulus):
        if x % p:
            b = 0
            for j in range(r):
                step = p**j
                b = next(z for z in range(b, b+step*p, step) if (x*z*a-1) % (p*step) == 0)
            counts[(b-x)%modulus] += 1
    return reduce_cyclotomic(counts, p)


def main():
    tests = [Q(-7,3),Q(-2),Q(1,5),Q(1),Q(3,2)]
    for c,t,x in product(tests,repeat=3):
        check_matrices(c,t,x)
    print(f'{len(tests)**3} exact rational tests of both matrix factorizations passed')
    total = flagged = nonzero = 0
    for p in [2,3,5,7,11]:
        for r in range(1,5):
            if p**r > 4000:
                continue
            for a in range(1,p):
                kl = direct_kloosterman(p, r, a)
                for d in range(-3, 2*r+1):
                    raw = exact_sum(p,r,d,a,-1)
                    if d == 2*r:
                        assert raw == kl
                        nonzero += any(raw)
                        flagged += raw != exact_sum(p,r,d,a,1)
                    elif r == 1:
                        assert raw == (-1,)+(0,)*(p-2)
                    else:
                        assert not any(raw)
                    total += 1
    assert nonzero and flagged
    print(f'{total} exact prime-power shell sums passed, {nonzero} nonzero boundary terms')
    print(f'Reversing the Fourier sign changes {flagged} boundary terms')
    print('Checks cover Q_p examples. The general local proof is in RANK3.md.')


if __name__ == '__main__':
    main()
