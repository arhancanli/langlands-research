"""Finite controls for the two interval criteria and the monodromy construction.

Run with python3 -I check_triangle.py. Uses the standard library. An exhaustive
negative search records the finite occupied pattern relative to the first
unfilled integer. Every possible next tile must start at that integer. A return
to the empty pattern gives a nonempty completed interval. These searches make
no inference about Galois representations or automorphy.
"""

from collections import deque
from itertools import product, combinations_with_replacement
from fractions import Fraction as F

def words(a,b,m):
    return tuple(i*a+j*b for i in range(m+1) for j in range(i+1))

def represent(v,k):
    return v % k <= v // k

def proposal(a,b,m):
    assert m >= 2 and 0 < a <= b
    if a == b:
        return False
    q,r = divmod(b,a)
    return represent(q+1,m+1) or (not r and represent(q,m+1))

def make(a,b,m):
    k = m+1
    for h in (b,a+b):
        q,r = divmod(h,a)
        if represent(q,k) and (not r or represent(q+1,k)):
            break
    else:
        raise ValueError((a,b,m))
    total = h*k*(k+1)
    slots = bytearray(total)
    A = words(a,b,m)
    B = tuple(m*(a+b)-x for x in A)
    pairs = 0
    for u in range(a):
        length = 1+(h-1-u)//a
        y, t = divmod(length,k)
        for i in range(y):
            w = k+(i<t)
            height = 2*k+1-w
            if h == b:
                x1,x2 = (a,0) if w==k+1 else (0,b)
            else:
                x1,x2 = (0,k*a) if w==k+1 else (0,k*a+b)
            for row in range(0,k*(k+1),height):
                beg = u+row*h
                for tile,offset in ((A,x1),(B,x2)):
                    for x in tile:
                        slots[beg+offset+x] += 1
                pairs += 1
            u+=w*a
        assert u >= h and u-a < h
    assert slots.count(1) == total and pairs == h
    return total

def search(A):
    if len(set(A)) < len(A):
        return 0
    U = sum(1<<x for x in A)
    V = sum(1<<(max(A)-x) for x in A)
    seen = {0}
    queue = deque([0])
    while queue:
        z = queue.popleft()
        for t in (U,V):
            if z&t:
                continue
            bits = z|t
            length = ((bits+1)&(-bits-1)).bit_length()-1
            state = bits >> length
            if state == 0:
                return -1
            if state not in seen:
                queue.append(state)
                seen.add(state)
    return len(seen)

def audit():
    yes = no = repeat = cells = states = 0
    for m in range(2,8):
        for a in range(1,10):
            for b in range(a,39):
                if proposal(a,b,m):
                    cells += make(a,b,m)
                    yes += 1
                else:
                    s = search(words(a,b,m))
                    assert s >= 0, (a,b,m)
                    states += s
                    repeat += int(s == 0)
                    no += int(s != 0)
    print("Lists checked",yes+no+repeat)
    print("Explicit interval tilings and occupied positions",yes,cells)
    print("Nontiling lists with distinct labels and reachable states",no,states)
    print("Repeated-label lists",repeat)

def progressions():
    n = tiles = 0
    for size in range(2,5):
        for step in combinations_with_replacement(range(1,14),size):
            for lengths in product((2,3,4),repeat=size):
                A = (0,)
                for l,h in zip(lengths,step):
                    A = tuple(x+i*h for x in A for i in range(l))
                expected = all(step[j+1] % (step[j]*lengths[j]) == 0
                               for j in range(size-1))
                assert (search(A) == -1) == expected, (step,lengths)
                tiles += expected
                n += 1
    print("Products of progressions checked and admitting tilings",n,tiles)


def near_threshold():
    for m in range(2,300):
        q = m*(m+1)-2
        assert not proposal(2,2*q+1,m)
        assert search(words(1,1,min(m,7))) == 0
        for j in range(m+2):
            assert proposal(2,2*(q+1+j)+1,m)
        assert proposal(1,m,m)
    print("Degrees with boundary and tail arithmetic checked",298)


def parts(n,largest=None):
    if n == 0:
        yield ()
        return
    for v in range(1,min(n,largest or n)+1):
        for tail in parts(n-v,v):
            yield (v,) + tail


def character(p):
    out = {}
    for n in p:
        for y in range(1-n,n,2):
            out[y] = 1+out.get(y,0)
    return out


def tensor_parts(a,b):
    return tuple(sorted((l for i in a for j in b
                         for l in range(i+j-1,abs(i-j),-2)),reverse=True))


def exchange():
    # Independent check using weights of the Deligne SL2.
    checked = 0
    for n in range(1,12):
        for a in parts(n):
            for b in parts(n):
                product_char = {}
                for i,v in character(a).items():
                    for j,w in character(b).items():
                        product_char[i+j] = product_char.get(i+j,0)+v*w
                t = tensor_parts(a,b)
                assert sum(t) == n*n
                assert character(t) == product_char
                assert t == tensor_parts(b,a)
                checked += 1
    print("Ordered partition pairs with character and flip checked",checked)
    for M in range(2,80,2):
        d = 2*M
        doubled = sorted(i+z+M//2 for i in range(M) for z in (M//2,-M//2))
        assert doubled == list(range(d))
        shifts = [i*d-d*(d-1)//2 for i in range(d)]
        assert all(z % 2 == 0 for z in shifts)
        assert shifts == [-z for z in reversed(shifts)]
        assert sorted(x+y+d*(d-1)//2 for x in doubled for y in shifts) == list(range(d*d))
    print("Even ranks with both consecutive weight assignments checked",39)
    def bound(n):
        return F(1,2) - F(1,1+n*(n+1)//2)
    assert bound(6)/2 == F(5,22) and bound(10)/3 == F(9,56)
    assert bound(9) == F(11,23)
    print("Exponent constants checked",bound(6)/2,bound(10)/3,bound(9))


if __name__ == "__main__":
    audit()
    progressions()
    near_threshold()
    exchange()
