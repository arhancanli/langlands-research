"""Real quadratic phase control. Run under python -I with mpmath installed.

The left side uses exact integer traces in Z[e] with e^2-T e+1=0.
The independent right side uses the two real embeddings and decaying tails.
Errors are diagnostics, with theoretical bounds in ClusterTail.lean.
"""
import mpmath as mp


def product(x, y, t):
    a, b = x
    c, d = y
    return a * c - b * d, a * d + b * c + t * b * d


def conjugate(x, t):
    a, b = x
    return a + t * b, -b


def trace(x, t):
    return 2 * x[0] + t * x[1]


def exact_angles(t, alpha, n):
    # Reduce Tr(alpha e^j / (e^n - 1)) modulo 1 with integer arithmetic.
    e = (0, 1)
    a, b = 1, 0
    for _ in range(n):
        a, b = product((a, b), e, t)
    den = (a - 1, b)
    conj = conjugate(den, t)
    norm, z = product(den, conj, t)
    assert z == 0 and norm < 0
    num = product(alpha, conj, t)
    out = []
    for _ in range(n):
        out.append(mp.mpf((-trace(num, t)) % (-norm)) / (-norm))
        num = product(num, e, t)
    return out


def check(t, alpha, periods):
    lam = (t + mp.sqrt(t * t - 4)) / 2
    r = 1 / lam
    a, b = alpha
    x = a + b * lam
    y = a + b * r
    norm = a * a + t * a * b + b * b
    assert abs(x * y - norm) < mp.mpf('1e-145')
    center = int(mp.nint(mp.log(abs(y / x)) / (2 * mp.log(lam))))
    amp = 2 * mp.pi * max(abs(x) * lam**center, abs(y) * r**center)
    proved_amp_sq = (2 * mp.pi)**2 * lam * abs(norm)
    assert amp**2 <= proved_amp_sq * (1 + mp.eps * 10000)
    m = int(mp.ceil(145 * mp.log(10) / mp.log(lam))) + 8
    J = range(center - m, center + m + 1)
    tau = 2 * mp.pi * mp.j
    z = {j: tau * (x * r**(-j) if j <= center else -y * r**j) for j in J}
    u = {j: mp.expm1(z[j]) for j in J}
    assert all(abs(u[j]) <= amp * r**abs(j - center) * (1 + mp.eps * 1000) for j in J)
    linear = mp.fsum(u.values())
    trunc = 2 * amp * r**(m+1) / (1-r)
    checks = []
    for n in periods:
        lhs = [mp.exp(tau * q) for q in exact_angles(t, alpha, n)]
        groups = [mp.mpc(0) for _ in range(n)]
        for j in J:
            groups[j % n] += z[j]
        phase_err = max(abs(w - mp.exp(v)) for w, v in zip(lhs, groups))
        assert phase_err < trunc + mp.mpf('1e-145'), (t, alpha, n, phase_err)
        corr = mp.fsum(u[j] * u[j+n] for j in J if j+n in u)
        residue = mp.fsum(lhs) - n - linear - corr
        tail = proved_amp_sq * r**(2*n) * (
            (2*n+1+2*r**2/(1-r**2))/(1-r) + r/(1-r)**2)
        assert abs(residue) <= tail + 6 * trunc + mp.mpf('1e-145')
        checks.append((phase_err, abs(residue)/tail, abs(residue), abs(corr+residue)/tail))
    return checks


def main():
    mp.mp.dps = 160
    periods = [1, 2, 3, 4, 5, 7, 8, 12, 19, 24, 30, 40, 48, 60, 72]
    generators = [(1, 0), (0, 1), (-1, 1), (3, -2), (7, 11), (-121, 13), (2341, -893)]
    print('Real quadratic traces in Z[e], e^2 - T e + 1 = 0')
    print('mpmath', mp.__version__, 'digits', mp.mp.dps, 'periods', periods)
    for t in [3, 4, 5, 7]:
        all_tests = [c for a in generators for c in check(t, a, periods)]
        pe, ratio, _, incorrect = map(max, zip(*all_tests))
        assert incorrect > mp.mpf('1e20'), 'omitting the correlation should break this control'
        print(f'T={t}   {len(all_tests)} cases   max phase error {mp.nstr(pe, 5)}   '
              f'max error/bound {mp.nstr(ratio, 6)}   '
              f'omitting adjacent terms yields {mp.nstr(incorrect, 4)} times bound')
    print('Passed. Numerical diagnostics only. See ClusterLimit.lean for the general inequality.')


if __name__ == '__main__':
    main()
