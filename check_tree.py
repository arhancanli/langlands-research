"""Check the root product on balls built from projective lines over Z/p^n."""
from collections import Counter

if not __debug__:
    raise RuntimeError("Run without -O")

def check(p,R):
    def rep(x,y,n):
        if x%p: return (1,(y*pow(x,-1,n))%n)
        assert y%p
        return ((x*pow(y,-1,n))%n,1)
    layers = [{None}]
    parent = {}
    for r in range(1,R+1):
        n=p**r
        lines={(1,y) for y in range(n)} | {(x,1) for x in range(0,n,p)}
        assert len(lines)==(p+1)*p**(r-1)
        layers.append(lines)
        for x,y in lines:
            parent[r,(x,y)]=None if r==1 else rep(x,y,n//p)
        lifts=Counter(parent[r,z] for z in lines)
        assert set(lifts)==layers[r-1]
        assert set(lifts.values())=={p+1 if r==1 else p}
        # The two standard elementary transformations act compatibly
        # with every reduction map, and transitively on each sphere.
        seen={(1,0)}
        todo=list(seen)
        while todo:
            x,y=todo.pop()
            for u,v in [(x+y,y),(-y,x)]:
                z=rep(u,v,n)
                assert z in lines
                assert parent[r,z]==(None if r==1 else rep(u,v,n//p))
                if z not in seen:
                    seen.add(z)
                    todo.append(z)
        assert seen==lines
    tests=0
    for d,lines in enumerate(layers):
        for point in lines:
            first=point
            for i in range(d,1,-1): first=parent[i,first]
            distances=Counter((d-1 if z==first else d+1) for z in layers[1])
            for m in range(1,R):
                expected=int(d==m+1)+(p+(m==1))*int(d==m-1)
                assert distances[m]==expected
                tests+=1
            if d==0: assert distances[1]!=p
    print("PASS p",p,"depth",R,"product entries",tests,"and reject missing root correction")

for p in (2,3,5,7): check(p,4)
