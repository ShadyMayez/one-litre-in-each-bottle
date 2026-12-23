# independent forward implementation straight from the definition
import itertools, sys
from collections import deque
def states(c,T):
    def rec(i,r):
        if i==len(c):
            if r==0: yield ()
            return
        for x in range(min(c[i],r)+1):
            for s in rec(i+1,r-x): yield (x,)+s
    return list(rec(0,T))
def succ(b,c):
    n=len(c)
    for x in range(n):
        for y in range(n):
            if x!=y:
                a=min(b[x],c[y]-b[y])
                if a>0:
                    l=list(b); l[x]-=a; l[y]+=a
                    yield x,y,tuple(l)
def dists(c,T,goal):
    S=states(c,T); pred={s:[] for s in S}
    for s in S:
        for _,_,t in succ(s,c): pred[t].append(s)
    d={goal:0}; q=deque([goal])
    while q:
        t=q.popleft()
        for s in pred[t]:
            if s not in d: d[s]=d[t]+1; q.append(s)
    return S,d
def thmM(n,k):
    if 3*k<=2*n-2: v=2*k
    elif 3*k==2*n-1: v=2*k-1
    else: v=2*n-k-1
    if (k==n-1 and k>=2) or (n,k) in ((4,2),(6,4),(7,4)): v-=1
    return v
def a(n): return n+n//3-1-(n in(3,4,6))
if __name__=="__main__":
    for n in range(1,9):
        S,d=dists(tuple(range(1,n+1)),n,(1,)*n)
        assert len(S)==len(d)
        M={};C={}
        for s in S:
            k=s.count(0); M[k]=max(M.get(k,0),d[s]); C[k]=C.get(k,0)+1
        mx=max(d.values())
        print(n,len(S),[M[k] for k in range(n)],[C[k] for k in range(n)],mx,sum(v==mx for v in d.values()),all(M[k]==thmM(n,k) for k in range(n)),mx==a(n),flush=True)
