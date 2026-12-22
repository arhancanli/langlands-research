"""G2 in characteristic three. Integral brackets, divided powers and lattices.

Roots are pairs of simple-root coefficients with short simple root first.
The two Cartan basis vectors are encoded by strings. A Laurent matrix is
a sparse map (degree, target basis vector, source basis vector) to F_3.
"""
from itertools import product
from math import factorial
from fractions import Fraction


def check(ok, *context):
    if not ok:
        raise ArithmeticError(context)


a, b, v, u, l, m = positives = [(1,0),(0,1),(1,1),(2,1),(3,1),(3,2)]


def neg(x):
    return -x[0], -x[1]


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


roots = positives + list(map(neg, positives))
short = [a,v,u]+list(map(neg,[a,v,u]))
long = [x for x in roots if x not in short]
cartan = ["H","K"]
basis = cartan+roots
ideal = ["H"]+short


def length(x):
    return 3 if x in short else 1


def coroot(x):
    return {"H":(length(x)*x[0])//3,"K":length(x)*x[1]}


def weight(t, x):
    i, j = x
    return (2*i-3*j if t == "H" else -i+2*j)


constants = {}
for x,y,r in [(a,b,1),(a,v,2),(a,u,3),(b,l,-1),(v,u,3)]:
    z = neg(add(x,y))
    for i,j,k in [(x,y,z),(y,z,x),(z,x,y)]:
        coeff = Fraction(r*length(z),length(k))
        check(coeff.denominator == 1)
        for h,g,s in [(i,j,1),(j,i,-1),(neg(i),neg(j),-1),(neg(j),neg(i),1)]:
            constants[h,g] = int(s*coeff)


def bracket(x, y):
    if x in cartan and y in cartan:
        return {}
    if x in cartan:
        return {y:weight(x,y)}
    if y in cartan:
        return {x:-weight(y,x)}
    z = add(x,y)
    if z == (0,0):
        return coroot(x)
    if z in roots:
        return {z:constants[x,y]}
    return {}


def jacobi():
    for x,y,z in product(basis,repeat=3):
        ans = {}
        for i,j,k in [(x,y,z),(y,z,x),(z,x,y)]:
            for t,r in bracket(j,k).items():
                for e,s in bracket(i,t).items():
                    ans[e] = ans.get(e,0)+r*s
        check(not any(ans.values()),"Jacobi",x,y,z)
    print("All 2744 ordered Jacobi triples over the integers")


def rank(matrix):
    rows = [[v % 3 for v in row] for row in matrix]
    i = 0
    for j in range(len(rows[0])):
        pivot = next((k for k in range(i,len(rows)) if rows[k][j]),None)
        if pivot is None:
            continue
        rows[i],rows[pivot] = rows[pivot],rows[i]
        rows[i] = [v * rows[i][j] % 3 for v in rows[i]]
        for k in range(i+1,len(rows)):
            rows[k] = [(x-rows[k][j]*y) % 3 for x,y in zip(rows[k],rows[i])]
        i += 1
    return i


def kirillov(theta):
    return [[sum(theta.get(e,0)*s for e,s in bracket(x,y).items())
             for y in basis] for x in basis]


def orbit_tests():
    k = kirillov({a:1,b:1})
    check(rank(k)==12, "canonical")
    for j in range(1,6):
        targets = [x for x in positives if sum(x)==j]
        sources = cartan if j==1 else [neg(x) for x in positives if sum(x)==j-1]
        block = [[k[basis.index(x)][basis.index(y)] for y in sources] for x in targets]
        check(rank(block)==len(targets),j,block)
    for c,i,j,d in product([1,2],range(3),range(3),range(3)):
        theta = {"K":c,a:i,v:j,u:d}
        s = rank(kirillov(theta))
        check((s==12)==(i*j!=0), "regularity",c,i,j,d,s)
        if i*j!=0 and not d:
            k = kirillov(theta)
            extra = [[int(x==neg(t)) for x in basis] for t in (a,u)]
            check(rank(k+extra)==14,"transverse")
            check(rank(k+[[int(x=="K") for x in basis]])==12,"toral tangent")
    print("Principal coadjoint orbit rank 12, all five height blocks, 54 singular-torus tests")


def times(A,B,mod=True):
    out = {}
    for (j,x,y),z in A.items():
        for (k,r,s),h in B.items():
            if r == y:
                key = (j+k,x,s)
                out[key] = out.get(key,0)+z*h
    return {k:(x%3 if mod else x) for k,x in out.items() if x%3 or (x and not mod)}


identity = {(0,x,x):1 for x in basis}


def root(g,s,degree):
    ad = {(0,x,y):c for y in basis for x,c in bracket(g,y).items() if c}
    result, power = dict(identity),identity
    for j in range(1,5):
        power = times(power,ad,False)
        for (_,x,y),c in power.items():
            check(c%factorial(j)==0,g,x,y,c,j)
            z = s**j*(c//factorial(j)) % 3
            if z:
                check(y not in ideal or x in ideal, "ideal",g,x,y,z)
                result[j*degree,x,y]=z
    check(not power)
    return result


def apply(theta,A):
    q = {}
    for (i,x,y),a0 in A.items():
        q[i,y]=q.get((i,y),0)+theta.get(x,0)*a0
    return {k:v%3 for k,v in q.items() if v%3}


def lattice_tests():
    for g in roots:
        check(times(root(g,1,-1),root(g,-1,-1))==identity)
    # g0 = (1-E21/t)(1-E32/t) with v first, then a.
    g0 = times(root(neg(v),-1,-1),root(neg(a),-1,-1))
    h0 = times(root(neg(a),1,-1),root(neg(v),1,-1))
    check(times(g0,h0)==identity)
    for c,eps in product([1,2],range(3)):
        theta = {"K":c,a:eps,v:eps}
        target = {(0,x):z for x,z in theta.items() if z}
        moved = apply(theta,h0)
        err = {k:z for k,z in moved.items() if k not in target}
        check(all(moved.get(k)==z for k,z in target.items()),"block",c,eps,moved)
        check(set(err) <= {(-2,l),(-2,m)},"cross roots",err)
        g,h = g0,h0
        for t in [l,m]:
            k = (-err.get((-2,t),0)*pow(c*coroot(t)["K"],-1,3))%3
            g = times(root(neg(t),k,-2),g)
            h = times(h,root(neg(t),-k,-2))
        check(times(g,h)==identity and apply(theta,h)==target,"corrected",c,eps)
        for T in [g,h]:
            check(min(i for i,x,y in T if y in ideal)==-3,"short pole")
            check(min(i for i,x,y in T)==-6,"adjoint pole")
        print(f"h(K)={c} perturbation={eps} long error={(err.get((-2,l),0),err.get((-2,m),0))}, "
              "corrected, poles 3 and 6 on both sides")


if __name__ == "__main__":
    jacobi()
    orbit_tests()
    lattice_tests()
