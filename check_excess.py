"""Height matrices for the principal coadjoint orbit over the integers.

Rows have height j+1 and columns have height j. For each finite
exceptional diagram we compute all maximal minors (including their
signs) and small-prime ranks. This script contains no geometry.
"""
from itertools import combinations
from math import gcd


def need(a,*context):
    if not a:
        raise ValueError(context)


def cartan(name):
    kind,n=name[0],int(name[1:])
    edges=[(i,i+1) for i in range(n-1)]
    if kind=='E':
        edges=[(0,1),(0,2),(2,3),(0,4)]+[(i-1,i) for i in range(5,n)]
    if kind=='D':
        edges[-1]=(n-3,n-1)
    m=[[2*int(i==j) for j in range(n)] for i in range(n)]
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


def add(x,y,n=1):
    return tuple(a+n*b for a,b in zip(x,y))


def sub(x,y):
    return add(x,y,-1)


def roots(m):
    simples=[tuple(int(i==j) for j in range(len(m))) for i in range(len(m))]
    work=simples[:]
    allroots=set(work)
    while work:
        x=work.pop()
        for i,b in zip(simples,m):
            y=add(x,i,-sum(a*c for a,c in zip(b,x)))
            if y not in allroots:
                work.append(y)
                allroots.add(y)
    return simples,allroots


def matrices(name):
    simple,r=roots(cartan(name))
    pos=sorted((x for x in r if min(x)>=0),key=lambda x:(sum(x),x))
    def string(x,d):
        m=0
        while add(x,d,m+1) in r:
            m+=1
        return m

    # R(i,x), L(i,x) are signed raising and lowering coefficients
    # for the edge x-i -> x. Pin the sign on one edge entering x.
    R,L={},{}
    for x in pos:
        if sum(x)==1:
            continue
        D=[i for i in simple if x!=i and sub(x,i) in r]
        i=D[0]
        for j in D:
            sg=1
            if j!=i:
                sg=-1 if sum(x)==2 else L[j,sub(x,i)]*R[i,sub(x,j)]
            sg=1 if sg>0 else -1
            R[j,x]=sg*(1+string(sub(x,j),tuple(-b for b in j)))
            L[j,x]=sg*(1+string(x,j))
        if sum(x)>2:
            for i in D:
                for j in D:
                    if i!=j:
                        # Apply f_j to the bracket defining e_x.
                        need(L[j,x]*R[i,x]==L[j,sub(x,i)]*R[i,sub(x,j)],name,x,i,j)
    h=max(map(sum,pos))
    levels=[[x for x in pos if sum(x)==k] for k in range(1,h+1)]
    out=[]
    for j in range(1,h):
        rows,cols=levels[j],levels[j-1]
        m=[]
        for x in rows:
            entry=[]
            for y in cols:
                i=sub(x,y)
                val=0
                if i in simple:
                    val=(1 if R[i,x]>0 else -1)*(1+string(y,x))
                entry.append(val)
            m.append(entry)
        out.append(m)
    return list(map(len,levels)),out


def det(m):
    n=len(m)
    if n==1:
        return m[0][0]
    return sum((-1)**j*v*det([a[:j]+a[j+1:] for a in m[1:]])
               for j,v in enumerate(m[0]) if v)


def content(m):
    k=len(m)
    return gcd(*(det([[r[i] for i in J] for r in m])
                 for J in combinations(range(len(m[0])),k)))


def rk(m,p):
    a=[[v%p for v in row] for row in m]
    k=0
    for j in range(len(m[0])):
        r=next((t for t in range(k,len(a)) if a[t][j]),None)
        if r is None:
            continue
        a[r],a[k]=a[k],a[r]
        for t in range(k+1,len(a)):
            a[t]=[(x*a[k][j]-y*a[t][j])%p for x,y in zip(a[t],a[k])]
        k+=1
    return k


TYPES={'G2':6,'F4':24,'E6':36,'E7':63,'E8':120}


def run():
    for name,n in TYPES.items():
        sizes,ms=matrices(name)
        need(sum(sizes)==n,name)
        values=[content(m) for m in ms]
        need(all(x>0 for x in values),values)
        table=[(j+1,c) for j,c in enumerate(values) if c>1]
        print(name,'positive',n,'maximal minor gcds greater than 1 (j,gcd)',table)
        for p in (2,3,5,7):
            deficits=[len(m)-rk(m,p) for m in ms]
            need(all((x%p==0)==bool(y) for x,y in zip(values,deficits)),name,p)
            if sum(deficits):
                print(' p',p,'(j,loss)',[(i+1,a) for i,a in enumerate(deficits) if a],
                      'excess coefficient at least',2*sum(deficits))
    for family,start in [('A',2),('B',2),('C',3),('D',4)]:
        data=[]
        for n in range(start,12):
            sizes,ms=matrices(family+str(n))
            values=[content(m) for m in ms]
            need(all(x>0 and not (x&(x-1)) for x in values),family,n,values)
            need((all(x==1 for x in values))==(family in ('A','B')),family,n)
            if family in ('C','D'):
                need(len(ms[1])-rk(ms[1],2)==1,n)
            data.append(sum(len(m)-rk(m,2) for m in ms))
        print(family,'ranks',start,'to 11, total rank losses at 2',data)


if __name__=='__main__':
    run()
