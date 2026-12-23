import itertools,sys,random
sys.path.insert(0,'.')
from small import states,succ
from collections import deque
seed=int(sys.argv[1]); random.seed(seed)
def graph(c,T,goal):
    S=states(c,T); ad={s:list(succ(s,c)) for s in S}; pr={s:[] for s in S}
    for s in S:
        for _,_,t in ad[s]: pr[t].append(s)
    d={goal:0};q=deque([goal])
    while q:
        t=q.popleft()
        for s in pr[t]:
            if s not in d: d[s]=d[t]+1;q.append(s)
    return S,ad,d
def typ(b,x,y,t,c):
    r=[]
    if b[y]==0 and t[y]==c[y] and t[x]>0: r.append('F')
    if b[y]==0 and t[x]==0: r.append('M')
    if b[y]>0 and t[x]==0: r.append('J')
    if b[y]>0 and t[y]==c[y] and t[x]>0: r.append('T')
    assert len(r)==1; return r[0]
def heavy(b,N): return sum(v%N==0 and v>=2*N for v in b)
def generic(b,N):
    v=[x for x in b if x]; p=len(v)
    return p>=2 and all(sum(v[i] for i in range(p) if m>>i&1)%N for m in range(1,(1<<p)-1))
stat=dict(walks=0,local=0,cl=0,Y=0,mix=0,tightz=0,maxlen=0,Ytight=0,cltight=0)
def local(c,N,S,ad):
    # all state/pour pairs: change of H
    for b in S:
        for x,y,t in ad[b]:
            stat['local']+=1
            ty=typ(b,x,y,t,c); mix=b[x]%N!=0 and b[y]%N!=0; dh=heavy(t,N)-heavy(b,N)
            assert t[x]%N==0 or t[y]%N==0
            if mix: assert ty in 'JT'
            if ty=='T' and mix: assert dh>=(1 if y else 0)
            elif ty=='J' and mix: assert dh>=0
            elif ty=='F': assert dh>=(0 if y else -1)
            elif ty=='M': assert dh==0
            elif ty=='J': assert dh>=-1
            elif ty=='T':
                assert dh>=-1
                if x==0: assert dh>=0
            if x==0 and b[0]==c[0]: assert ty!='F' and not mix
def walk(c,N,b,ad,d,eps,goal,maxl=4000):
    n=len(c);p0=[]
    while b!=goal:
        if len(p0)>maxl: return None
        if random.random()<eps: x,y,t=random.choice(ad[b])
        else: x,y,t=random.choice([e for e in ad[b] if d[e[2]]==d[b]-1])
        p0.append((b,x,y,t));b=t
    return p0
def check(c,N,b0,P):
    n=len(c);k=b0.count(0);p=n-k
    cnt=dict(F=0,M=0,J=0,T=0);Y=set();seen=set()
    Q=[{i} if b0[i] else set() for i in range(n)]
    mixn=z=z1=f1=G=D=jj=tt=0; gen=N>1 and generic(b0,N)
    for b,x,y,t in P:
        ty=typ(b,x,y,t,c);cnt[ty]+=1
        if y not in seen:
            seen.add(y)
            if b0[y]==0 and y>0 and ty=='F': Y.add(y)
        # clusters: merge all bottles sharing cluster
        if ty in 'FM': Q[y]=Q[x]
        else:
            U=Q[x]|Q[y]; A,B=Q[x],Q[y]
            for i in range(n):
                if Q[i] and (Q[i]==A or Q[i]==B): Q[i]=U
        if t[x]==0: Q[x]=set()
        if N==1:
            for i in range(n):
                if t[i]:
                    stat['cl']+=1
                    r=1+cnt['J']+sum(b0[a]-1 for a in Q[i])
                    assert Q[i] and t[i]<=r and len(Q[i])<=1+cnt['J']+cnt['T']
                    stat['cltight']+=t[i]==r
        mix=b[x]%N!=0 and b[y]%N!=0
        if mix:
            mixn+=1
            if ty=='T': z+=1; z1+=y==0
        else:
            jj+=ty=='J'; tt+=ty=='T'
            if ty in 'JT' and heavy(t,N)<heavy(b,N): D+=1
            if ty=='F' and y==0: f1+=1
            if x==0 and b[0]==c[0]: G+=1
    l=len(P);f,m,j,tq=(cnt[a] for a in 'FMJT')
    assert f==k+j and l==k+2*j+m+tq
    stat['walks']+=1;stat['maxlen']=max(stat['maxlen'],l)
    if N==1:
        one=b0[0]==0; assert l>=2*k-one+2*j+tq-len(Y)
        stat['Y']+=1; stat['Ytight']+=l==2*k-one+2*j+tq-len(Y)
        return len(Y),j,tq
    if gen:
        stat['mix']+=1
        assert mixn==p-1 and z1+f1<=1+G and z<=1+G+D and G+D<=2*jj+m+tt and l==k+2*(p-1)-z+2*jj+m+tt
        assert l>=2*n-k-3
        stat['tightz']+=z==1+G+D
if __name__=="__main__":
    import time
    t0=time.time();lim=float(sys.argv[2])
    pool=[]
    for n in range(2,7):
        cl=[(1,)+t for t in itertools.combinations_with_replacement(range(2,n+1),n-1)]
        for c in random.sample(cl,min(len(cl),4))+[tuple(range(1,n+1))]:
            for N in ([1,1,5,7] if n<=3 else [1,1,5] if n==4 else [1,1,3] if n==5 else [1,1]):
                pool.append((c,N))
    random.shuffle(pool)
    for c,N in pool:
        if time.time()-t0>lim: break
        n=len(c);cc=tuple(N*x for x in c);goal=(N,)*n
        S,ad,d=graph(cc,N*n,goal);local(cc,N,S,ad)
        SS=[s for s in S if s!=goal and (N==1 or generic(s,N))]
        if not SS: continue
        for _ in range(1500):
            b=random.choice(SS)
            P=walk(cc,N,b,ad,d,random.choice([0,0,.1,.3,.6]),goal)
            if P: check(cc,N,b,P)
    print(stat,"time",round(time.time()-t0,1))
