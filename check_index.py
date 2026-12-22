"""Integer root data and intersection counts for Hecke detection.

Use a paired root and coroot orbit, retaining the coroot lattice over
the integers before testing the toral functionals at small primes.
The checks concern root data, jets and degrees, not sheaf operations.
"""
from itertools import product
from collections import Counter


def need(ok,*args):
    if not ok:
        raise ValueError(args)


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def shift(x,i,s):
    return x[:i]+(x[i]-s,)+x[i+1:]


def cartan(name):
    kind,n=name[0],int(name[1:])
    edges=[(i,i+1) for i in range(n-1)]
    if kind=='E':
        edges=[(0,1),(0,2),(2,3),(0,4)]+[(i-1,i) for i in range(5,n)]
    if kind=='D':
        edges[-1]=(n-3,n-1)
    m=[[2*int(i==j) for j in range(n)]for i in range(n)]
    for i,j in edges:
        m[i][j]=m[j][i]=-1
    if kind=='G':
        m[0][1]=-3
    if kind=='B':
        m[-1][-2]=-2
    if kind=='C':
        m[-2][-1]=-2
    if kind=='F':
        m[2][1]=-2
    return m


def determinant(m):
    if len(m)==1:
        return m[0][0]
    return sum((-1)**j*v*determinant([r[:j]+r[j+1:] for r in m[1:]])
               for j,v in enumerate(m[0]) if v)


def paired(m):
    mt=list(zip(*m))
    unit=[tuple(int(i==j) for i in range(len(m))) for j in range(len(m))]
    work=[(e,e) for e in unit]
    seen={}
    while work:
        x,y=work.pop()
        if x in seen:
            need(y==seen[x],x,y)
            continue
        seen[x]=y
        need(dot(y,tuple(dot(r,x) for r in m))==2,x,y)
        for i,r in enumerate(m):
            work.append((shift(x,i,dot(r,x)),shift(y,i,dot(mt[i],y))))
    high=max(seen,key=sum)
    orbit={high}
    work=[high]
    while work:
        x=work.pop()
        for i,r in enumerate(m):
            y=shift(x,i,dot(r,x))
            if y not in orbit:
                orbit.add(y)
                work.append(y)
    return seen,sorted(orbit),high,unit


def witness(name,nroots,nlong):
    m=cartan(name)
    d,long,top,unit=paired(m)
    need(len(d)==nroots and len(long)==nlong,name)
    pairs={x:dot(d[top],[dot(row,x) for row in m]) for x in d}
    need(all(v in (-1,0,1) or x==top or tuple(-z for z in x)==top
             for x,v in pairs.items()),name,'strings')
    need(pairs[top]==2 and sum(v for v in pairs.values() if v>0)==2*sum(d[top]),name)
    # In decreasing simple-long span, adjoin reflected coroots
    # that add an individual short simple coroot with coefficient 1.
    cols=[d[x] for x in unit if x in long]
    known={i for i,x in enumerate(unit) if x in long}
    while len(cols)<len(unit):
        nxt=next((r for r in long if min(r)>=0 and
                  sum(v for i,v in enumerate(d[r]) if i not in known)==1),None)
        need(nxt is not None,name,'integrality witness')
        cols.append(d[nxt])
        known.update(i for i,z in enumerate(d[nxt]) if z)
    need(abs(determinant(cols))==1,name,'basis')
    return {x:d[x] for x in long},2*sum(d[top])


def challenge(name,long,p):
    # For every h on the simple coroots over F_p, a regular
    # deformation has one degree per flag with nonzero pairing.
    # Evaluate only once for equal projective classes of coroots.
    counts=Counter()
    for c in long.values():
        row=[z%p for z in c]
        iv=pow(next(z for z in row if z),-1,p)
        counts[tuple(z*iv%p for z in row)]+=1
    weights=list(counts.items())
    n=len(next(iter(long)))
    # Enumerate linear forms in radix p, one projective row at
    # a time. Keep degrees over the integers.
    length=p**n
    degree=[0]*length
    for row,mult in weights:
        vals=[0]
        for coeff in row:
            vals=[(v+a*coeff)%p for a in range(p) for v in vals]
        for i,v in enumerate(vals):
            if v:
                degree[i]+=mult
    need(degree[0]==0 and min(degree[1:])>0,name,p)
    return length-1,min(degree[1:]),max(degree[1:]),sum(1 for v in degree[1:] if v%p==0)


def jets(p):
    checks=0
    for c,z,q in product(range(1,p),range(p),range(p)):
        # Coefficients at a fixed flag. The unipotent translation
        # at order t contributes -c*x; terms at t^2 stay invisible.
        # Conjugate F by the inverse of the truncated root matrix
        # I+(tx+t^2 q)E, retaining degrees zero, one and two.
        def mul(a,b):
            return [[sum(a[i][k]*b[k][j] for k in range(2))%p
                     for j in range(2)] for i in range(2)]
        def series(a,b):
            blocks=[]
            for m in range(3):
                terms=[mul(a[i],b[m-i]) for i in range(m+1)]
                blocks.append([[sum(t[i][j] for t in terms)%p for j in range(2)]
                               for i in range(2)])
            return blocks
        I,F,Z=[[1,0],[0,1]],[[0,0],[1,0]],[[0,0],[0,0]]
        def evaluate(x):
            L=[I,[[0,-x],[0,0]],[[0,-q],[0,0]]]
            R=[I,[[0,x],[0,0]],[[0,q],[0,0]]]
            low,mid,high=series(series(L,[F,Z,Z]),R)
            need(low==F and mid==[[(-x)%p,0],[0,x]],p,x)
            need(high==[[(-q)%p,(-x*x)%p],[0,q]],p,x,q)
            return (z*low[1][0]+c*mid[0][0])%p
        roots=[x for x in range(p) if evaluate(x)==0]
        need(roots==[z*pow(c,-1,p)%p],p,c,z)
        checks+=1
    return checks


if __name__=='__main__':
    tests={'G2':(12,6,[2,3]),'F4':(48,24,[2,3]),
           'E6':(72,72,[2,3,5]),'E7':(126,126,[2,3,5]),
           'E8':(240,240,[2,3,5])}
    for n in range(2,11):
        tests['A'+str(n)]=(n*(n+1),n*(n+1),[])
        tests['B'+str(n)]=(2*n*n,2*n*(n-1),[])
        tests['C'+str(n)]=(2*n*n,2*n,[])
        if n>=4:
            tests['D'+str(n)]=(2*n*(n-1),2*n*(n-1),[])
    print('Highest coroot, unique direction of grade 2 and integral basis')
    total=0
    for kind,(n,m,ps) in tests.items():
        long,dim=witness(kind,n,m)
        for p in ps:
            count,lo,hi,bad=challenge(kind,long,p)
            total+=count
            print(kind,'d',dim,'p',p,'nonzero toral vectors',count,
                  'degrees',lo,hi,'divisible by p',bad)
    print('Root systems',len(tests),'exceptional nonzero vectors',total)
    print('Single-jet equations at p = 2,3,5,7,11',sum(jets(p) for p in [2,3,5,7,11]))
