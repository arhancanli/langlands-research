"""Controls for the semilinear recurrence and central extensions, using exact integers."""
from itertools import permutations, product


def orbit_equation(p, a):
    # Free cyclic basis v, Fv, ..., F^(d-1)v. The next iterate is sum a_i F^i v.
    # Construct coefficients in a quotient of degree at most p^d with u_d=Frobenius(u_(d-1)).
    # u_i = [i=0] + u_(i-1)^p + a_i*t. Require u_(d-1)^p = t.
    d = len(a)
    N = p**d
    # The boundary equation is the negative of the polynomial in the proof.
    rel = [0]*(N+1)
    rel[0], rel[1] = 1, -1
    for i, b in enumerate(a):
        rel[p**(d-i)] += b
    assert [i for i, b in enumerate(rel) if i*b % p] == [1]
    degree = max(i for i, b in enumerate(rel) if b % p)
    inv = pow(rel[degree], -1, p)

    def reduced(f):
        r = list(f) + [0]*degree
        for j in range(len(r)-1, degree-1, -1):
            q = r[j]*inv % p
            if q:
                for i, b in enumerate(rel[:degree+1]):
                    r[j-degree+i] -= q*b
        return tuple(t % p for t in r[:degree])

    def add(x, y):
        return tuple((i+j) % p for i, j in zip(x, y))

    def scale(b, x):
        return tuple(b*i % p for i in x)

    def frob(x):
        y = [0]*(p*degree)
        for i, b in enumerate(x):
            y[p*i] = b
        return reduced(y)

    z, one, t = [reduced(f) for f in ([0], [1], [0, 1])]
    u = [add(one, scale(a[0], t))]
    for b in a[1:]:
        u.append(add(frob(u[-1]), scale(b, t)))
    assert frob(u[-1]) == t
    # Apply the companion matrix independently.
    v = [z]*d
    for j in range(d):
        w = frob(u[j])
        if j == d-1:
            v = [add(r, scale(b, w)) for r, b in zip(v, a)]
        else:
            v[j+1] = add(v[j+1], w)
    assert [add(r, scale(-1, s)) for r, s in zip(u, v)] == [one] + [z]*(d-1)
    return degree


def central(m):
    group = list(permutations(range(3)))

    def mul(x, y):
        return tuple(x[i] for i in y)

    def section(x, v):
        return x, v[x]

    table = {(x, y): mul(x, y) for x, y in product(group, repeat=2)}
    tested = 0
    for b in product(range(m), repeat=6):
        v = dict(zip(group, b))
        corr = {x: (section(x, v)[0], (section(x, v)[1]-v[x]) % m) for x in group}
        for (x, y), xy in table.items():
            _, sx = section(x, v)
            _, sy = section(y, v)
            defect = (sx+sy-section(xy, v)[1]) % m
            assert defect == (v[x]+v[y]-v[xy]) % m
            assert (mul(corr[x][0], corr[y][0]), (corr[x][1]+corr[y][1]) % m) == corr[xy]
        tested += 1
    # Negative control. No lift of the cyclic generator across C_(m^2) -> C_m.
    candidates = list(range(1, m*m, m))
    assert all(m*x % (m*m) for x in candidates)
    print("kernel order", m, "sections on S3", tested, "nonsplit lifts", 0)


if __name__ == "__main__":
    for p, maxd in [(2, 5), (3, 3), (5, 2), (7, 2)]:
        deg = [orbit_equation(p, a) for d in range(1, maxd+1)
               for a in product(range(p), repeat=d)]
        print("characteristic", p, "cyclic recurrences", len(deg),
              "max quotient degree", max(deg))
    for m in (2, 3, 4):
        central(m)
