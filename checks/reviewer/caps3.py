import itertools,subprocess,re,sys
from concurrent.futures import ThreadPoolExecutor
jobs=[]
for n,Ns in ((2,[2,3,5,8]),(3,[2,3,4,5,7,11]),(4,[2,3,4,5,6,7,8,9,11]),(5,[2,3,4,5,6,7,8]),(6,[2,3,4,5,6,7])):
    for t in itertools.combinations_with_replacement(range(2,n+1),n-1):
        for N in Ns: jobs.append((n,N,(1,)+t))
def run(j):
    n,N,c=j
    o=subprocess.run(["env","OMP_NUM_THREADS=1","./bfs",str(N)]+list(map(str,c)),capture_output=True,text=True).stdout
    return j,o
bad=0;eq0=[0,0];g=0;over=[];unr=0
with ThreadPoolExecutor(1) as ex:
    for (n,N,c),o in ex.map(run,jobs):
        st,re_=map(int,re.search(r"states=(\d+) reach=(\d+)",o).groups())
        unr+=st!=re_
        mx=int(re.search(r"max=(\d+)",o).group(1))
        if mx>2*n-3: over.append((n,N,c,mx))
        for k,lo,hi,lb in re.findall(r" (\d+):(\d+)\.\.(\d+)\(lb (\d+)\)",o):
            g+=1
            if int(lo)<int(lb): bad+=1; print("BAD",o)
            if k=="0": eq0[int(hi)==2*n-3]+=1
print("jobs",len(jobs),"generic (caps,N,k) groups",g,"bad",bad,"k=0 groups with max == 2n-3?",eq0,"unreached cases",unr)
print("max>2n-3:",len(over),over[:20])
