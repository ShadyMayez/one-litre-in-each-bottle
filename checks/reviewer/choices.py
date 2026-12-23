# every state allowed by the choices in Prop 'lower' cases 1-4, for all capacity lists c_i>=i
import itertools,sys
sys.path.insert(0,'.')
from small import dists,thmM
def comps(bounds,total):
    if not bounds:
        if total==0: yield ()
        return
    for v in range(min(bounds[0],total)+1):
        for r in comps(bounds[1:],total-v): yield (v,)+r
def chosen(n,k):
    p=n-k; out=[]
    if 3*k<=2*n-2:
        bd=[0]+[{2:1,3:2,4:3}.get(i,2) for i in range(2,p+1)]
        for d in comps(bd,k): out.append(tuple(x+1 for x in d)+(0,)*k)
        lab=1
    elif 3*k==2*n-1:
        h=(n-2)//3; out=[(0,2)+(3,)*h+(0,)*(n-h-2)]; lab=2
    elif 3*k==2*n:
        h=n//3; out=[(0,2,3,4)+(3,)*(h-3)+(0,)*(n-h-1)]; lab=3
    else:
        q=n-2*p+1; lab=4
        lo=q-p+1
        for d in comps([i-3 for i in range(lo,q+1)],n-3*p):
            out.append((0,)*(lo-1)+tuple(x+3 for x in d)+(0,)*(n-q))
    return lab,out
nmax=int(sys.argv[1]); cnt={1:0,2:0,3:0,4:0}; bad=0
for n in range(2,nmax+1):
    lists=[c for c in itertools.product(*[range(i,n+1) for i in range(1,n+1)]) if c[0]==1 and all(c[i]<=c[i+1] for i in range(n-1))]
    if n>=8:
        import random; random.seed(1); lists=random.sample(lists,6)+[tuple(range(1,n+1)),(1,)+(n,)*(n-1)]
    ch={}
    for k in range(1,n):
        if (k==n-1 and k>=2) or (n,k) in((4,2),(6,4),(7,4)): continue
        lab,o=chosen(n,k); assert o,(n,k); ch[k]=(lab,o)
        for s in o: assert sum(s)==n and s.count(0)==k and all(x<=i+1 for i,x in enumerate(s)),(n,k,s)
    for c in lists:
        S,d=dists(c,n,(1,)*n)
        for k,(lab,o) in ch.items():
            for s in o:
                cnt[lab]+=1
                if d[s]<thmM(n,k): bad+=1; print("BAD",c,s,d[s],thmM(n,k))
print("checked",cnt,"bad",bad)
