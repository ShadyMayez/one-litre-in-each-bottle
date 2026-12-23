# claim |Y|<=2j+t for every walk from the chosen states (cases 1-3), 2j+m+t>=2p-1 (case 4)
import sys,itertools,random
sys.path.insert(0,'.')
seed=int(sys.argv[1])
exec(open('paths.py').read().split('if __name__')[0])
exec(open('choices.py').read().split("nmax=int")[0])
import time
t0=time.time();tot={};tight={}
for n in [2,3,4,5,6,7,8,9]:
    allc=[(1,)+t for t in itertools.combinations_with_replacement(range(2,n+1),n-1) if all(t[i]>=i+2 for i in range(n-1))]
    for c in [tuple(range(1,n+1))]+random.sample(allc,min(3 if n<8 else 1,len(allc))):
        if time.time()-t0>85: break
        S,ad,d=graph(c,n,(1,)*n)
        for k in range(1,n):
            if (k==n-1 and k>=2) or (n,k) in((4,2),(6,4),(7,4)): continue
            lab,o=chosen(n,k)
            for _ in range(400):
                b=random.choice(o);P=walk(c,1,b,ad,d,random.choice([0,0,.1,.3,.6]),(1,)*n)
                if not P: continue
                Y,j,t=check(c,1,b,P)
                if lab<4: assert Y<=2*j+t,(c,b,P); s=2*j+t-Y
                else: s=len(P)-k-(2*(n-k)-1); assert s>=0
                tot[lab]=tot.get(lab,0)+1; tight[lab]=tight.get(lab,0)+(s==0)
print(tot,tight,round(time.time()-t0,1))
