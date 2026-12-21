"""High-precision binomial recovery using endpoint recurrences for the window.
Run using Python -I with mpmath. Diagnostics only."""
from math import comb
import mpmath as mp

mp.mp.dps = 116
I, tau = mp.j, 2*mp.pi


def weights(n, k, ell, left, right):
    # v_m = C(n,m) int_{left}^{right} x^(m-1-i y_k) (1-x)^(n-m) dx
    # Integrate the derivative of x^(m-i y_k) (1-x)^(n-m). Work backwards.
    s = -I*k*tau/ell
    v = [0]*(n+2)
    for m in range(n, 0, -1):
        end = right**(m+s)*(1-right)**(n-m)-left**(m+s)*(1-left)**(n-m)
        v[m] = ((m+1)*v[m+1]+comb(n, m)*end)/(m+s)
    return [2*x/ell for x in v]


def evaluate(lam, sizes):
    ell = mp.log(lam)
    a0 = 2/(2*lam+1)
    a1 = lam*a0
    rho = 1-a0
    freq = [-157, -13, -6, -3, -1, 1, 2, 6, 8, 19, 41, 271]
    target = (-3, 1, 2)
    c = {k: mp.mpc((abs(k)+1)**3, 3*k-2)/(11-2*I*k) for k in freq}
    P = {k: [mp.mpc(1)] for k in freq}
    for k in freq:
        for j in range(1, max(sizes)+1):
            P[k].append(P[k][-1]*j/(j-I*k*tau/ell))
    # Form full moments. Mask the other parity and a
    # growing prefix, to make accidental use of either parity detectable.
    raw = [mp.fsum(c[k]*P[k][j] for k in freq) for j in range(max(sizes)+1)]
    records = []
    print('lambda', mp.nstr(lam, 6), 'geometric factor',mp.nstr(rho,7))
    for n in sizes:
        first = max(1, int(mp.ceil(n*a0/2)))
        stats = []
        for k in target:
            v = weights(n, k, ell, a0, a1)
            if k == 1 and n == sizes[0]:
                for m in (first, first+3, n-2):
                    fn = lambda x: x**(-1-I*k*tau/ell)*x**m*(1-x)**(n-m)
                    q = 2*comb(n,m)/ell*mp.quad(fn,[a0,a1])
                    assert abs(q-v[m]) < mp.mpf('1e-98')
            for p in (0, 1):
                use = range(first+(p-first)%2,n+1,2)
                mass = mp.fsum(abs(v[m]) for m in use)
                assert mass <= 2
                masked = [raw[m] if m >= first and m%2 == p else mp.nan for m in range(n+1)]
                out = mp.fsum(v[m]*masked[m] for m in use)/P[k][n]
                # Wrong control weights reverse the sign of the log-frequency.
                bad = mp.fsum(mp.conj(v[m])*masked[m] for m in use)/P[k][n]
                epsilon = abs(out-c[k])
                full = mp.fsum(v[j]*raw[j] for j in range(max(1,2-p), n+1,2))
                bound = (2*n*rho**(n-1))*mp.fsum(abs(t) for t in c.values())
                assert abs(full-P[k][n]*c[k]) <= bound + mp.mpf('1e-101')
                stats.append((epsilon, mass, abs(bad-c[k])))
        worst, norm, wrong = map(max, zip(*stats))
        print('%4d  first %3d  max error %9s   raw weight norm %7s   wrong %s'
              % (n,first,mp.nstr(worst,4),mp.nstr(norm,5),mp.nstr(wrong,4)))
        assert wrong > 1
        records.append(worst)
    assert records[-1] < mp.mpf('1e-13')
    assert all(y < x for x, y in zip(records,records[1:]))


if __name__ == '__main__':
    assert __debug__
    evaluate((3+mp.sqrt(5))/2,[120,240,480,960])
    evaluate(3+2*mp.sqrt(2), [180, 360, 720, 1440])
    print('48 parity tests passed. Frequencies include both signs, with six independent quadratures.')
