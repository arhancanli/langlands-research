"""Check the exponents for the principal coadjoint flag maps.

For characteristic two also act by actual ordered root subgroups on
the coadjoint vector. All signs are then immaterial. This is a control
calculation, not a verifier of the geometric arguments.
"""
from math import comb
from pathlib import Path
from runpy import run_path

R = run_path(str(Path(__file__).with_name("check_excess.py")))
cartan, roots, add, sub, need, matrices, rk = (R[f] for f in
    ("cartan", "roots", "add", "sub", "need", "matrices", "rk"))


def bits(row):
    return sum((v & 1) << i for i, v in enumerate(row))


def bit_indices(x):
    while x:
        a = x.bit_length()-1
        yield a
        x ^= 1 << a


def elimination(rows):
    piv = {}
    ker = []
    def reduce(v, mask=0):
        while v:
            i = v.bit_length()-1
            if i not in piv:
                break
            a, b = piv[i]
            v, mask = v ^ a, mask ^ b
        return v, mask
    for i, row in enumerate(rows):
        v, mask = reduce(bits(row), 1 << i)
        if v:
            piv[v.bit_length()-1] = v, mask
        else:
            ker.append(mask)
    return ker, reduce


def radical_table(name, p):
    n, b = matrices(name)
    h = 1+len(n)
    defects = {i: len(m)-rk(m,p) for i,m in enumerate(b,2)}
    active = [i for i in defects if defects[i]]
    for i in active:
        need(defects[i] == 1 and i%p, name,p,i)
    drops = [i for i, (x,y) in enumerate(zip(n,n[1:]+[0]),2) if x>y]
    return n,b,h,active,drops


def char_two(name, blocks, h, active):
    simple, allr = roots(cartan(name))
    lev = {j: sorted(b for b in allr if sum(b)==j) for j in range(1,h)}
    lev[h] = []
    sol = {i: elimination(rows) for i,rows in enumerate(blocks,2)}
    sol[h] = elimination([])
    # Ignore toral coordinates: all acting roots have height at least three.
    # If the Chevalley root string from b back along a has length d,
    # the absolute coefficient for b+r*a is binomial(d+r,r).
    def act(s, a):
        need(sum(a) >= 3,name,a)
        out = s.copy()
        for top in s:
            b = sub(top,a)
            r = 1
            while b in allr:
                d = 0
                while sub(b,tuple((d+1)*z for z in a)) in allr:
                    d += 1
                if comb(d+r,r) % 2:
                    out.symmetric_difference_update({b})
                b, r = sub(b,a), r+1
        return out

    def product(word):
        s = set(simple)
        for a in word:
            s = act(s,a)
        return s

    def part(s,i):
        return bits([tuple(-z for z in b) in s for b in lev[i-1]])

    def word(i,m):
        return [lev[i][a] for a in bit_indices(m)]

    ended = {}
    corrections = []
    for j in reversed(active):
        ker = sol[j][0]
        need(len(ker)==1,name,j)
        w = word(j,ker[0])
        s = product(w)
        need(part(s,j)==0,name,j)
        for i in range(j+1,h+1):
            v = part(s,i)
            if not v:
                continue
            need(i%j==0,name,j,i)
            rem,mask = sol[i][1](v)
            if rem and i in ended:
                k,other,r = ended[i]
                need(k%j==0 and rem==r,name,j,i)
                w = other + w
                s = product(w)
                rem,mask = sol[i][1](part(s,i))
                need(rem==0,name,j,i)
                corrections.append((j,k))
            if rem:
                power = i//j
                need(power & (power-1) == 0,name,j,i)
                ended[i] = (j,w,rem)
                break
            w += word(i,mask)
            s = product(w)
            need(part(s,i)==0,name,j,i)
        else:
            raise ValueError((name,j,"no terminal weight"))
        need(all(part(s,k)==0 for k in range(2,i)),name,j)
    if name[0] in 'EF':
        for i,(j,w,_) in sorted(ended.items()):
            print("  word",j,"to",i, " ".join("".join(map(str,t)) for t in w))
    return dict(sorted((j,i) for i,(j,w,r) in ended.items())),corrections


def classical(m):
    jumps = {}
    for j in range(3,m+1,2):
        i = j
        while i <= m:
            i *= 2
        jumps[j] = i
    return jumps


def inspect(name,p,expected):
    n,b,h,active,drops = radical_table(name,p)
    need(sorted(expected)==active,name,active)
    values = list(expected.values())
    need(len(values)==len(set(values)) and set(values)<=set(drops),name,p)
    for j,i in expected.items():
        a = i
        while a%p==0:
            a //= p
        need(a==j and i>j,name,p,i)
        if p>2:
            need([v for v in drops if v in {j*p**e for e in range(1,h+1)}]==[i],name,p,j)
    if p==2:
        found,cor = char_two(name,b,h,active)
        need(found==expected,name,p,found)
    n = [n[0]]+n+[0]
    for g in (2,3,10,41,103):
        sizes = [0]+[g]+[(2*i-1)*(g-1) for i in range(2,h+1)]
        gain = sum(sizes[i]-sizes[j] for j,i in expected.items())
        need(gain==2*(g-1)*sum(i-j for j,i in expected.items()),name,g)
        base = sum((n[i-1]-n[i])*sizes[i] for i in range(2,h+1))
        new = 0
        for i in range(2,h+1):
            block = (n[i-1]-n[i]+int(i in active))*sizes[i]
            block -= sum(sizes[j] for j,e in expected.items() if e==i)
            need(block>=0,name,p,i)
            new += block
        need(new==base,name,p)
    e = 2*sum(i-j for j,i in expected.items())
    print(name,"p",p,"jumps",expected,"excess coefficient",e,
          "jet length",max(i//j for j,i in expected.items()))


def main():
    cases = [("G2",2,{3:6}), ("F4",2,{3:6}), ("F4",3,{4:12}),
             ("E6",2,{3:6}), ("E6",3,{4:12}), ("E7",2,{3:6,5:10,9:18}),
             ("E7",3,{4:12}), ("E8",2,{3:24,5:20,9:18,15:30}),
             ("E8",3,{4:12,10:30}), ("E8",5,{6:30})]
    for case in cases:
        inspect(*case)
    for m in range(3,23):
        for name in ("C"+str(m), "D"+str(m+1)):
            inspect(name,2,classical(m))


if __name__ == "__main__":
    main()
