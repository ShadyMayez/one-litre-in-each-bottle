import sys; sys.path.insert(0,'.')
from small import *
def sim(b,c,moves):
    b=list(b);cnt=0
    for x,y in moves:
        a=min(b[x],c[y]-b[y])
        assert a>0; b[x]-=a;b[y]+=a;cnt+=1
    return b,cnt
def B(b,n,N):
    c=[N*(i+1) for i in range(n)]
    mv=[(i,n-1) for i in range(n-2) if b[i]>0]
    if b[n-2]<c[n-2]: mv.append((n-1,n-2))
    mv+=[(i,i-1) for i in range(n-2,0,-1)]
    r,k=sim(b,c,mv); assert r==[N]*n; return k
def C(b,n,N):
    c=[N*(i+1) for i in range(n)]
    mv=[(i,n-1) for i in range(1,n-1) if b[i]>0]
    tg=list(range(n-3,0,-1)); src=n-1
    for t in tg: mv.append((src,t)); src=t
    mv.append((0,n-2)); mv.append((src,0))
    r,k=sim(b,c,mv); assert r==[N]*n,(b,r); return k
def A(b,c):
    b=list(b);cnt=0;n=len(b)
    def p(x,y):
        nonlocal cnt
        a=min(b[x],c[y]-b[y]); assert a>0; b[x]-=a;b[y]+=a;cnt+=1
    if b[0]==1: p(0,b.index(0))
    while True:
        i=next(i for i in range(1,n) if b[i]>=2)
        o=[j for j in range(1,n) if b[j]==0]
        p(i,0)
        if not o: break
        p(0,o[0])
    assert b==[1]*n; return cnt
for n,N in ((2,1),(2,5),(3,1),(3,4),(3,7),(4,1),(4,3),(4,7),(5,1),(5,3),(5,5),(6,1),(6,3),(7,1),(7,2),(8,1),(9,1)):
    for s in states(tuple(N*(i+1) for i in range(n)),n*N):
        k=s.count(0);e=(s[-1]>0)+(s[-2]>0)
        assert B(s,n,N)<=2*n-k-1-e
        if n>=3 and s[0]==N: assert C(s,n,N)<=2*n-k-2
        if N==1 and k: assert A(s,tuple(range(1,n+1)))==2*k-(s[0]==0)
print("algorithms of Lemma 1 ok")
for n in (8,):
    S,d=dists(tuple(range(1,n+1)),n,(1,)*n)
    print(n,{k:max(d[s] for s in S if s[0]==1 and s.count(0)==k) for k in range(0,n-1)})
