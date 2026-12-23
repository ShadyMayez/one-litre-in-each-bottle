# minimum over ALL walks from b to goal of path functionals (Bellman-Ford), generic b
import sys,itertools
sys.path.insert(0,'.')
exec(open('paths.py').read().split('if __name__')[0].replace('seed=int(sys.argv[1]); random.seed(seed)',''))
def run(c,N):
    n=len(c);cc=tuple(N*x for x in c);goal=(N,)*n
    S,ad,d=graph(cc,N*n,goal)
    gens=[s for s in S if generic(s,N)]
    if not gens: return
    # reachable set
    R=set(gens);st=list(gens)
    while st:
        b=st.pop()
        for _,_,t in ad[b]:
            if t not in R: R.add(t);st.append(t)
    E=[]
    for b in R:
        for x,y,t in ad[b]:
            ty=typ(b,x,y,t,cc);mix=b[x]%N!=0 and b[y]%N!=0
            G=int(x==0 and b[0]==cc[0]);D=int((not mix) and ty in 'JT' and heavy(t,N)<heavy(b,N))
            zz=int(mix and ty=='T');w2=0 if mix else {'J':2,'M':1,'T':1,'F':0}[ty]
            fill=int(y==0 and ((mix and ty=='T') or ty=='F'))
            E.append((b,t,(G+D-zz, w2-zz, G-fill, w2-G-D, int(mix))))
    out=[]
    for idx in range(5):
        INF=10**6;v={b:INF for b in R};v[goal]=0
        for it in range(3*len(R)):
            ch=False
            for b,t,w in E:
                if v[t]<INF and v[t]+w[idx]<v[b]: v[b]=v[t]+w[idx];ch=True
            if not ch: break
        else: raise SystemExit("negative cycle")
        out.append(min(v[g] for g in gens))
    # max mixing = min of -mixing
    v={b:10**6 for b in R};v[goal]=0
    while True:
        ch=False
        for b,t,w in E:
            if v[t]<10**6 and v[t]-w[4]<v[b]: v[b]=v[t]-w[4];ch=True
        if not ch: break
    okmix=all(-v[g]==n-g.count(0)-1 for g in gens)
    # min mixing
    v={b:10**6 for b in R};v[goal]=0
    while True:
        ch=False
        for b,t,w in E:
            if v[t]+w[4]<v[b]: v[b]=v[t]+w[4];ch=True
        if not ch: break
    okmix&=all(v[g]==n-g.count(0)-1 for g in gens)
    assert out[0]>=-1 and out[1]>=-1 and out[2]>=-1 and out[3]>=0 and okmix
    print(c,N,"gens",len(gens),"min(G+D-z, 2j'+m+t'-z, G-z1-f1, slack)",out[:4],"mixing==p-1 on every walk:",okmix,flush=True)
part=sys.argv[1]
if part=='a':
    for n,Ns in ((2,(3,5)),(3,(3,5,7)),(4,(4,5))):
        for t in itertools.combinations_with_replacement(range(2,n+1),n-1):
            for N in Ns: run((1,)+t,N)
if part=='b': run((1,2,3,4,5),5)
if part=='c': run((1,2,2,5,5),5)
if part=='d': run((1,2,3,4),9); run((1,2,2,2,2),7)
