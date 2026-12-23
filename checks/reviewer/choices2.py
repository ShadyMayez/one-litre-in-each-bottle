import itertools,sys,random
sys.path.insert(0,'.')
src=open('choices.py').read().split("nmax=int")[0]; exec(src)
from small import a
random.seed(int(sys.argv[2])); n=int(sys.argv[1]); m=int(sys.argv[3])
allc=[(1,)+t for t in itertools.combinations_with_replacement(range(2,n+1),n-1) if all(t[i]>=i+2 for i in range(n-1))]
print(len(allc),"lists")
L=[tuple(range(1,n+1))]+random.sample(allc,min(m,len(allc)))
cnt={1:0,2:0,3:0,4:0};bad=0
ch={k:chosen(n,k) for k in range(1,n-1)}
for c in L:
    S,d=dists(c,n,(1,)*n)
    if max(d.values())<a(n): bad+=1; print("best",c)
    for k,(lab,o) in ch.items():
        assert o
        for s in o:
            assert sum(s)==n and s.count(0)==k and all(x<=i+1 for i,x in enumerate(s))
            cnt[lab]+=1
            if d[s]<thmM(n,k): bad+=1; print("BAD",c,s,d[s],thmM(n,k))
print(n,len(L),cnt,"bad",bad)
