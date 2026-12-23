import itertools,subprocess,re,sys,random,time
sys.path.insert(0,'.')
from small import thmM,a
from concurrent.futures import ThreadPoolExecutor
random.seed(7);t0=time.time()
def L(n): return [(1,)+t for t in itertools.combinations_with_replacement(range(2,n+1),n-1) if all(t[i]>=i+2 for i in range(n-1))]
jobs=L(9)+random.sample(L(10),150)+random.sample(L(11),40)
def run(c):
    if time.time()-t0>100: return c,None
    return c,subprocess.run(["env","OMP_NUM_THREADS=1","./bfs","1"]+list(map(str,c)),capture_output=True,text=True).stdout
bad=0;done={}
with ThreadPoolExecutor(1) as ex:
    for c,o in ex.map(run,jobs):
        if o is None: continue
        n=len(c);done[n]=done.get(n,0)+1
        M={int(k):int(v) for k,v in re.findall(r" (\d+):(-?\d+)",o.split("k:max")[1])}
        if int(re.search(r"max=(\d+)",o).group(1))<a(n): bad+=1;print("best",c)
        for k in range(1,n):
            if M[k]<thmM(n,k): bad+=1;print("lower",c,k)
print(done,"bad",bad,round(time.time()-t0,1))
