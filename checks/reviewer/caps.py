# all capacity lists c_i>=i (truncated at n): Prop lower, Thm best; and Prop large for all c_i>=2 
import itertools
from small import dists,thmM,a
import sys
sys.path.insert(0,'.')
bad=0;tot=0;pl=0;plsharp=[0,0]
for n in range(1,8):
    for tail in itertools.combinations_with_replacement(range(2,n+1),n-1) if n>1 else [()]:
        c=(1,)+tail
        S,d=dists(c,n,(1,)*n)
        assert len(S)==len(d)
        if all(c[i]>=i+1 for i in range(n)):
            tot+=1
            M={}
            for s in S: k=s.count(0); M[k]=max(M.get(k,0),d[s])
            if max(d.values())<a(n): bad+=1; print("Thm best fails",c)
            for k in range(1,n):
                if (n,k) in((4,2),(6,4),(7,4)): continue
                if M.get(k,-1)<thmM(n,k): bad+=1; print("Prop lower fails",c,k,M.get(k))
        for s in S:
            k=s.count(0)
            if k==0: assert d[s]==0; continue
            e=[c[i] for i in range(1,n) if s[i]==0]
            v=2*k-(s[0]==0)
            assert d[s]<=v          # Lemma upper (a)
            if all(e[r]>=min(n,k+r+1) for r in range(len(e))):
                pl+=1
                if d[s]!=v: bad+=1; print("Prop large fails",c,s,d[s])
            else: plsharp[d[s]==v]+=1
        if n>=2 and all(x>=n for x in tail): assert max(d.values())==2*n-3,(c,)
print("lists",tot,"prop large states",pl,"not covered (short, equal)",plsharp,"bad",bad)
