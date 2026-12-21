"""Exact independent controls for the displacement and grid argument.

The field Q(zeta_8) has two complex places. Treat the identity embedding as S
and the embedding zeta_8 -> zeta_8^3 as T. Use no floating point arithmetic.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from random import Random
from math import prod

rng = Random(20261221)


@dataclass(frozen=True)
class K:
    a: tuple

    @staticmethod
    def scalar(v):
        return v if isinstance(v, K) else K((Q(v),Q(0),Q(0),Q(0)))

    def __add__(self, other):
        return K(tuple(x+y for x,y in zip(self.a,K.scalar(other).a)))

    __radd__ = __add__

    def __neg__(self):
        return K(tuple(-x for x in self.a))

    def __sub__(self, other):
        return self + (-K.scalar(other))

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        other = K.scalar(other)
        z = [Q(0)] * 4
        for j,b in enumerate(other.a):
            for i,a in enumerate(self.a):
                z[(i+j)%4] += (-1 if i+j >= 4 else 1)*a*b
        return K(tuple(z))

    __rmul__ = __mul__

    def auto(self,k):
        z = [Q(0)] * 4
        for i,a in enumerate(self.a):
            z[(k*i)%4] += (-1 if (k*i)%8 >= 4 else 1)*a
        return K(tuple(z))

    def conj(self):
        return self.auto(7)

    def tau(self):
        return self.auto(3)

    def sq(self):
        return self*self.conj()

    def reciprocal(self):
        adj = self.conj()*self.tau().sq()
        norm = self*adj
        assert norm == K.scalar(norm.a[0]) and norm.a[0] > 0
        return K(tuple(b/norm.a[0] for b in adj.a))

    def __truediv__(self, other):
        return self*K.scalar(other).reciprocal()

    def __rtruediv__(self, other):
        return self.reciprocal()*other


def row(a,b,c,d):
    return tuple(map(K.scalar,(a,b,c,d)))


def mul(f,g):
    a,b,c,d = f
    u,v,w,x = g
    return row(a*u+b*w,a*v+b*x,c*u+d*w,c*v+d*x)


def n(z):
    return row(1,z,0,1)


def lower(z):
    return row(1,0,z,1)


def inversion(z,h):
    den = z.sq() + h*h
    return -z.conj()/den, h/den


def random_k(den=1):
    return K(tuple(Q(rng.randint(-5,5),den) for _ in range(4)))


def is_integral_phase(t):
    return all(b == 0 for b in t.a[1:]) and t.a[0].denominator == 1


def check_cyclotomic():
    w = row(0,1,-1,0)
    wrong_phase = wrong_matrix = 0
    trials = 144
    for j in range(trials):
        x = random_k((j%7)+2)
        c = random_k()* (10+j)
        d = c-x
        y = Q(j%13+1, j%5+1)
        p = d*(y*y)/(d.sq()+y*y)
        h = d.sq()*y/(d.sq()+y*y)
        assert inversion(p,h) == (-1/d, K.scalar(1/y))
        assert inversion(p-d,h) == (1/d, y/d.sq())
        # At T, put k = w g and compare the displaced lower and upper points.
        g = row(1,random_k(),0,1)
        left_T = mul(w,mul(n(x.tau()-c.tau()),g))
        right_T = mul(lower(d.tau()),mul(w,g))
        assert left_T == right_T
        wrong_matrix += left_T != mul(lower(d.tau()),mul(w,mul(n(x.tau()),g)))
        # Finite shear after removing the fixed integral n(c).
        assert mul(w,n(d)) == mul(lower(-d),w)
        assert mul(n(d),n(-c)) == n(-x)
        # The sign convention is psi_infty(t)=exp(2 pi i Tr(t)).
        # Its negative gives the finite character. A second shift at T
        # changes the answer by exp(2 pi i (tau(t)+conj(tau(t)))).
        t = x*random_k()
        trace_s = t+t.conj()
        trace_t = t.tau()+t.tau().conj()
        assert trace_s+trace_t == K.scalar(4*t.a[0])
        assert is_integral_phase(4*t.a[0]-trace_s-trace_t)
        wrong_phase += not is_integral_phase(4*t.a[0]-trace_s)
    assert wrong_matrix > 100 and wrong_phase > 70
    print('Q(zeta_8) exact displacement and trace tests',trials)
    print('Extraneous T-shift fails',wrong_matrix,'matrix tests and',wrong_phase,'Fourier sign tests')


def lagrange_coeff(n,shift,i,j):
    # Coefficient of X^i in the j-th cardinal polynomial at t-shift.
    p = [Q(1)]
    for t in range(n):
        if t == j:
            continue
        p = [(a*(shift-t)+b)/(j-t) for a,b in zip(p+[Q(0)],[Q(0)]+p)]
    return p[i]


def check_tensor():
    count = 0
    for d,n in [(1,9),(2,6),(3,4),(4,3)]:
        for _ in range(6):
            offsets = [Q(rng.randrange(1,17),17) for i in range(d)]
            J = list(product(range(n),repeat=d))
            terms = {rng.choice(J): Q(rng.randrange(-9,10),7) for i in range(7)}
            def val(r):
                return sum(a*prod((b-u)**e for b,u,e in zip(r,offsets,k)) for k,a in terms.items())
            values = [(r,val(r)) for r in J]
            for k in (next(iter(terms)),rng.choice(J)):
                rows = [[lagrange_coeff(n,u,i,j) for j in range(n)] for u,i in zip(offsets,k)]
                recovered = sum(b*prod(row[j] for row,j in zip(rows,r)) for r,b in values)
                assert recovered == terms.get(k,Q(0))
                count += 1
    print('Exact shifted-grid matrix inverses tested on',count,'polynomial coefficients')


def check_signs():
    count = 0
    for m in range(1,13):
        for e in product([-1,1],repeat=m):
            s = prod(e)
            s_rev = prod(-v for v in e)
            assert (-1)**(m+1)*s_rev == -s
            for i in range(m):
                assert prod(e[:i]+(-e[i],)+e[i+1:]) == -s
            count += 1
    print('Sign patterns through twelve selected places',count)


if __name__ == '__main__':
    check_cyclotomic()
    check_tensor()
    check_signs()
