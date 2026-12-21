"""Independent finite trace and phase tests for BACKGROUND.md. Needs mpmath."""
import importlib.util
import pathlib
import math
import mpmath as mp

spec = importlib.util.spec_from_file_location("check_orbit", pathlib.Path(__file__).with_name("check_orbit.py"))
ar = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ar)


def check(t, n, d, alpha):
    e = (0, 1)
    p = (1, 0)
    for _ in range(n):
        p = ar.product(p, e, t)
    q = (p[0] - 1, p[1])
    qc = ar.conjugate(q, t)
    norm, zero = ar.product(q, qc, t)
    assert zero == 0
    if math.gcd(norm, d) != 1:
        return None
    # Work in the order modulo d. Find b with bq = -1 mod d by enumeration.
    b = next((u, v) for u in range(d) for v in range(d)
             if tuple(z % d for z in ar.product(q, (u, v), t)) == (d - 1, 0))
    u, v = ar.product(q, b, t)
    a = ((u+1)//d, v//d)
    assert ar.product(a, (d, 0), t) == (u+1, v)
    expected = ar.exact_angles(t, ar.product(alpha, a, t), n)
    ab = ar.product(alpha, b, t)
    tau = 2 * mp.pi * mp.j
    lam = (t + mp.sqrt(t*t-4)) / 2
    r = 1 / lam
    x = 2 * mp.pi * (alpha[0] + alpha[1] * lam) / d
    y = -2 * mp.pi * (alpha[0] + alpha[1] * r) / d
    # Recover the background with the order-two recurrence for Tr(ab e^j).
    start = ar.trace(ab, t) % d
    step = ar.trace(ar.product(ab, e, t), t) % d
    bg = [start]
    a0, a1 = start, step
    while (a1, (t*a1-a0) % d) != (start, step):
        bg.append(a1)
        a0, a1 = a1, (t * a1 - a0) % d
    roots = [mp.exp(tau * z/d) for z in bg]
    beta = lambda j: roots[j % len(roots)]
    direct = [mp.exp(tau * z) for z in expected]
    orbital = [beta(j)*mp.exp(mp.j * (x * r**(n-j) + y * r**j)/(1-r**n)) for j in range(n)]
    err = max(abs(z-w) for z, w in zip(orbital, direct))
    assert err < mp.mpf('1e-143')
    m = int(mp.ceil(132*mp.log(10)/mp.log(lam))) + 5
    # Only evaluate positive exponents through the compatibility relation.
    um1 = {j: mp.expm1(mp.j*x*r**(-j)) for j in range(-m, 0)}
    vm1 = {j: mp.expm1(mp.j*y*r**j) for j in range(m+1)}
    for j in range(-m,0):
        vm1[j] = beta(j+n)/beta(j)*(1+um1[j])-1
    for j in range(m+1):
        um1[j] = beta(j)/beta(j+n)*(1+vm1[j])-1
    base = mp.fsum(beta(j) for j in range(n))
    linear = (mp.fsum(beta(j+n)*um1[j] for j in range(-m,0))
              + mp.fsum(beta(j)*vm1[j] for j in range(m+1)))
    adj = mp.fsum(beta(j+n)*um1[j]*vm1[j+n] for j in range(-m, m-n+1))
    wrong = mp.fsum(beta(j)*um1[j]*vm1[j+n] for j in range(-m, m-n+1))
    diff = mp.fsum(direct) - base - linear
    B = abs(x*y)
    L = 2*(abs(x)+abs(y))*r/(1-r)
    rho = r**n
    bound = rho**2 * (((2*n+1)*B + L)/(1-rho) + n*B*rho/(1-rho)**2)
    assert abs(diff-adj) < bound + mp.mpf('1e-125')
    return err, abs(diff-adj)/bound, abs(diff-wrong)/bound


def main():
    mp.mp.dps = 155
    for t in [3, 4, 7]:
        tests = []
        for d in [2,3,5,7,11]:
            for n in [5,9,15,22,31,39,47,53,63]:
                for alpha in [(1,0),(-2,3)]:
                    v = check(t,n,d,alpha)
                    if v:
                        tests.append(v)
        err, ratio, incorrect = map(max,zip(*tests))
        assert incorrect > mp.mpf('1e15')
        print(f'T={t}   {len(tests)} cases   max phase error {mp.nstr(err, 5)}   '
              f'max error/bound {mp.nstr(ratio, 5)}   wrong background ratio {mp.nstr(incorrect, 5)}')
    print('Passed. Only coprime numerator and denominator. These are numerical controls.')


if __name__ == '__main__':
    main()
