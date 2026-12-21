from itertools import product

def residues(f, g, p):
    f=list(f)
    while len(f)>=len(g):
        a=f.pop()
        r=len(f)+1-len(g)
        for j,c in enumerate(g[:-1]):
            f[r+j]=(f[r+j]-a*c)%p
    return any(i%p for i in f)

def kinds(f,p):
    if any(not residues(f,[a,1],p) for a in range(p)):
        return None
    ds=[(a,b) for a,b in product(range(p),repeat=2) if not residues(f,[a,b,1],p)]
    return '5' if not ds else ('23',ds)


from fractions import Fraction as Q
if not __debug__:
    raise RuntimeError("Assertions are required")

def diff(f):
    return [k*a for k,a in enumerate(f) if k]

def rem(f,g):
    a=list(map(Q,f))
    while len(a)>=len(g):
        q=a.pop()/g[-1]
        r=len(a)+1-len(g)
        for j,c in enumerate(g[:-1]):
            a[r+j]-=q*c
    while a and not a[-1]:
        a.pop()
    return a

def variation(z):
    return sum(a*b<0 for a,b in zip(z,z[1:]))

def roots(f):
    st=[f,diff(f)]
    while len(st[-1])>1:
        st.append([-a for a in rem(*st[-2:])])
    return variation([g[-1]*(-1)**(len(g)-1) for g in st])-variation([g[-1] for g in st])

def disc(f):
    n=9
    a=[]
    for h in (f,diff(f)):
        for j in range(n+1-len(h)):
            a.append([0]*j+list(reversed(h))+[0]*(n-j-len(h)))
    a=[list(map(Q,r)) for r in a]
    d=Q(1)
    for i in range(n):
        j=next(j for j in range(i,n) if a[j][i])
        if i!=j:
            a[i],a[j]=a[j],a[i]
            d=-d
        d*=a[i][i]
        for j in range(i+1,n):
            q=a[j][i]/a[i][i]
            a[j]=[x-q*y for x,y in zip(a[j],a[i])]
    assert d.denominator==1
    return int(d)

# With no linear divisor in degree 5, a quadratic divisor forces the
# residual cubic to be irreducible. The two factors are then distinct.
for f,p,r,q in [((1,-4,0,0,0,1),13,3,(7,7)),
                ((-1,-1,0,0,0,1),2,1,(1,1)),
                ((1,64,0,-20,0,1),17,5,(9,3))]:
    assert kinds(f,3)=='5' and kinds(f,p)==('23',[q])
    assert roots(f)==r
    D=disc(f)
    assert D!=0 and D%3 and D%p and ((D<0)==(r==3))
    print('PASS ascending',f,'disc',D,'real roots',r,'5 at 3, 2+3 at',p,'quadratic',q)
