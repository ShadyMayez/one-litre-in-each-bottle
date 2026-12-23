import sys; sys.path.insert(0,'.')
from small import *
for n,N in ((2,1),(2,7),(3,1),(3,2),(3,7),(3,10),(4,1),(4,2),(4,5),(4,7),(5,1),(5,2),(5,4),(6,1),(6,2),(7,1)):
    c=tuple(N*i for i in range(1,n+1)); S,d=dists(c,n*N,(N,)*n); assert len(S)==len(d)
    tb=tc=0
    for s in S:
        k=s.count(0); e=(s[n-1]>0)+(s[n-2]>0)
        assert d[s]<=2*n-k-1-e; tb+=d[s]==2*n-k-1-e
        if n>=3 and s[0]==N: assert d[s]<=2*n-k-2; tc+=d[s]==2*n-k-2
        assert d[s]<=2*n-3
    print(n,N,len(S),"b tight",tb,"c tight",tc)
for c in ((1,3,3),(1,4,4,4)):
    n=len(c)
    S,d=dists(tuple(2*x for x in c),2*n,(2,)*n); m=max(d.values()); print(c,"half litres, max",m,"2n-3 =",2*n-3,[s for s in S if d[s]==m][:4])
    S,d=dists(tuple(3*x for x in c),3*n,(3,)*n); m=max(d.values()); print(c,"third litres, max",m,[ (s,s.count(0)) for s in S if d[s]==m][:4])
