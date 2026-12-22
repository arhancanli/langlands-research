"""Finite checks for the level theorem and the three-point example."""
from fractions import Fraction
from itertools import product
from pathlib import Path
from runpy import run_path

R = run_path(str(Path(__file__).with_name("check_excess.py")))
cartan, roots, need = (R[k] for k in ("cartan", "roots", "need"))


def solve(rows, rhs):
    """Return rational coefficients of rhs in the ordered coroot rows."""
    m = [list(map(Fraction, w)) + [Fraction(b)]
         for w, b in zip(zip(*rows), rhs)]
    for j in range(len(m)):
        i = next(i for i in range(j, len(m)) if m[i][j])
        m[j], m[i] = m[i], m[j]
        m[j] = [x/m[j][j] for x in m[j]]
        for i in range(len(m)):
            if i != j:
                m[i] = [x-m[i][j]*y for x,y in zip(m[i], m[j])]
    return [r[-1] for r in m]


def vertices():
    types = ([s+str(n) for s, lo in zip("ABCD", (1,2,2,4))
              for n in range(lo, 13)] + ["E6","E7","E8","F4","G2"])
    lifts = []
    for typ in types:
        m = cartan(typ)
        simp, rt = roots(m)
        rho = [1]*len(m)
        need(all(a.denominator == 1 for a in solve(m, [2]*len(m))), typ)
        candidates = []
        for j, mu in enumerate([(0,)*len(m)]+simp):
            if any(abs(sum(a*b for a,b in zip(x,mu))) > 1 for x in rt):
                continue
            if all(c.denominator == 1 for c in solve(m, [1-a for a in mu])):
                candidates.append(j)
        need(len(candidates) == 1, typ, candidates)
        target = candidates[0]
        need((target == 0) == all(c.denominator == 1 for c in solve(m,rho)),typ)
        if not target:
            lifts.append(typ)
        if typ[0] == "A":
            need((target == 0) == (len(m)%2 == 0),typ)
        if typ[0] in "EFG":
            need(bool(target) == (typ == "E7"),typ)
    print(len(types),"root systems with unique dominant representative in the alcove")
    print("Integral in the simply connected group:", " ".join(lifts))


def mul(x, y):
    a,b,c,d=x
    r,s,t,u=y
    return tuple(z%2 for z in (a*r+b*t,a*s+b*u,c*r+d*t,c*s+d*u))


def sign(x):
    pts = [(1,0),(0,1),(1,1)]
    a,b,c,d=x
    perm = [pts.index(((a*u+b*v)%2,(c*u+d*v)%2)) for u,v in pts]
    return (-1)**sum(perm[i]>perm[j] for i in range(3) for j in range(i+1,3))


def signs():
    group = [x for x in product(range(2),repeat=4) if (x[0]*x[3]-x[1]*x[2])%2]
    need(len(group)==6)
    for x,y in product(group, repeat=2):
        need(sign(mul(x,y)) == sign(x)*sign(y))
    need(sign((1,1,0,1))==-1)
    # Nonzero sign lines in functions on the frames modulo bundle automorphisms.
    survivors = []
    for d in range(13):
        if d == 0:
            image = [(x,x,x) for x in group]
        else:
            # homogeneous form at [0:1], [1:1], [1:0]
            values = {(a[0],sum(a)%2,a[-1]) for a in product(range(2),repeat=d+1)}
            image = [tuple((1,w,0,1) for w in z) for z in values]
        frames=set(product(group,repeat=3))
        orbits={}
        while frames:
            g,h,i=min(frames)
            orb={(mul(x,g),mul(y,h),mul(z,i)) for x,y,z in image}
            need(orb <= frames and len(orb)==len(image))
            for t in orb:
                orbits[t]=min(orb)
            frames-=orb
        # A sign eigenfunction is determined by its value at one frame.
        # Transport that value along all right actions and check the relations.
        values={}
        compatible=True
        for (x,y,z),rep in orbits.items():
            val=sign(x)*sign(y)*sign(z)
            if values.setdefault(rep,val) != val:
                compatible=False
        trace = sum(sign(x)*sign(y)*sign(z) for x,y,z in image)
        need(trace==int(compatible)*len(image),d)
        if trace:
            survivors.append(d)
        if d <= 3:
            print("Degree difference",d,"stabilizer image",len(image),
                  "sign dimension",trace//len(image))
    need(survivors==[1])
    for bits in product(range(2),repeat=3):
        d = sum(bits)
        entries = [(a,d-a) for a in range(-12,13)
                   if a >= d-a and 2*a-d in survivors]
        need(len(entries)==d%2, bits)
    print("All eight vertex patterns checked with degree differences through 12")


def finite_layer():
    # Finite analogues of the Frobenius defect calculation for the central lift.
    count=0
    for n in (2,3,4,5,6,7,8):
        points=list(product(range(n), repeat=2))
        for a,b,c,d in product(range(n),repeat=4):
            image={((a*x+b*y)%n,(c*x+d*y)%n) for x,y in points}
            mult=sum((a*x+b*y)%n == (c*x+d*y)%n == 0 for x,y in points)
            need(len(image)*mult==len(points))
            need(all((mult*x%n,mult*y%n) in image for x,y in points))
            count+=1
    print(count,"finite endomorphisms. Kernel size kills cokernel in each case.")


if __name__ == "__main__":
    vertices()
    signs()
    finite_layer()
