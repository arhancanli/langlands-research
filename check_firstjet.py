"""Checks for the moving quasi-minuscule calculation.

The root and bracket routines are shared with check_excess. For each
tested irreducible system compare the entire graded dimension polynomial
on the exceptional fibre, including the degree shift. This is a check
of the numerical inputs only. No geometric theorem is tested here.
"""
from collections import Counter
from itertools import product
from pathlib import Path
from runpy import run_path

R = run_path(str(Path(__file__).with_name("check_excess.py")))
cartan, roots, add, sub, need, matrices, rk = (R[f] for f in
    ("cartan", "roots", "add", "sub", "need", "matrices", "rk"))


def flags(name):
    m = cartan(name)
    simple, r = roots(m)
    top = max(r, key=sum)
    pos = {x for x in r if sum(x) > 0}
    orbit = {top}
    todo = [top]
    while todo:
        x = todo.pop()
        for a, row in zip(simple, m):
            y = add(x, a, -sum(i*j for i, j in zip(x, row)))
            if y not in orbit:
                orbit.add(y)
                todo.append(y)
    P, H = Counter(), Counter()
    for b in sorted(orbit):
        # The negative root -a moves the line exactly if a=b or b-a is a root.
        grade = sum(b == a or sub(b, a) in r for a in pos)
        P[grade] += 1
        if sum(b) < 0:
            H[grade] += 1
        elif b not in simple:
            desc = [sub(b, a) for a in simple if sub(b, a) in pos]
            need(desc and all(add(b, x) not in r for x in desc), name, b)
            H[grade-1] += 1
    d = max(P)+1
    need(d % 2 == 0 and min(P) == 0 and min(H) >= 0, name)
    need(all(P[i] == P[d-1-i] for i in range(d)), name)
    ic = Counter({i: P[i]-P[i-1] for i in range(d//2)})
    ell = len(set(simple) & orbit)
    need(min(ic.values()) >= 0 and sum(ic.values()) == ell, name)
    # Link cohomology from the primitive part of H^*(G/P).
    need(all(P[i]-ic[i] == H[i-1] for i in range(d)), name)
    need(sum(H.values()) == len(orbit)-ell, name)
    return len(orbit), ell, d, tuple(H[i] for i in range(d-1))


def defects():
    tests = [("C3", 2), ("D4", 2), ("G2", 2), ("F4", 3), ("E6", 3), ("E8", 5)]
    for name, p in tests:
        levels, blocks = matrices(name)
        j = p+1
        h = len(levels)+1
        kernel = [(i, len(B)-rk(B,p)) for i,B in enumerate(blocks,2) if rk(B,p)<len(B)]
        need(kernel == [(j,1)] and p*j == h, name, kernel)
        need(levels[j-2] == levels[j-1], name)
        print(name, "p", p, "defect at", j, "top weight", h)


def sl_two():
    # All first jets over F_2. A distinct scalar differential twist
    # changes the derivative pair by a multiple of the original pair.
    tested = 0
    for b,c,u,v in product(range(2), repeat=4):
        if not (b or c):
            continue
        z = (b*v-c*u) % 2
        common = [(x,y) for x,y in ((0,1),(1,0),(1,1))
                  if (c*x*x+b*y*y)%2 == (v*x*x+u*y*y)%2 == 0]
        need(len(common) == 1-z, b,c,u,v,common)
        for r,s,m,n in product(range(2), repeat=4):
            if not (r*n-s*m)%2:
                continue
            for a in range(2):
                B, C = c*m*m+b*n*n, c*r*r+b*s*s
                U, V = v*m*m+u*n*n+a*B, v*r*r+u*s*s+a*C
                need((B*V-C*U)%2 == z, b,c,u,v)
                tested += 1
    print("SL2 jet, frame and scale tests", tested)


def main():
    series = [f + str(i) for f, a in zip("ABCD", (1,2,2,4)) for i in range(a, 13)]
    extra = ["G2","F4","E6","E7","E8"]
    for name in series+extra:
        n,l,d,H = flags(name)
        if name in extra:
            print(name, "long", n, "simple long", l, "resolution dimension", d,
                  "section ranks", H)
    print("Entire shifted polynomial verified for", len(series+extra), "root systems")
    defects()
    sl_two()


if __name__ == "__main__":
    main()
