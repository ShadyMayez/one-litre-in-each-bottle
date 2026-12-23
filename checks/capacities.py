# runs ./bottles for all (small n) or random capacity lists 1=c1<=c2<=...<=cn with ci>=i (capacities above n act like n)
import itertools,random,subprocess,sys
exe=sys.argv[1];random.seed(5);bad=0;cnt=0;best={}
def run(N,c):
    global bad,cnt
    r=subprocess.run([exe,str(N)]+[str(x) for x in c],capture_output=True,text=True);cnt+=1
    if r.returncode: bad+=1;print(r.stdout.strip())
    return int(r.stdout.split("max int ")[1].split()[0])
def lists(n): return [(1,)+t for t in itertools.product(*[range(i,n+1) for i in range(2,n+1)]) if list(t)==sorted(t)]
for n in range(2,8):
    L=lists(n);v=[run(1,c) for c in L];print("n",n,"integer starts:",len(L),"capacity lists; min and max of the worst case:",min(v),max(v),"2n-3 =",2*n-3)
for n,N,m in((3,7,99),(4,7,99),(5,7,42),(6,5,12)):
    L=lists(n);L=L if len(L)<=m else random.sample(L,m)
    for c in L: run(N,c)
    print("n",n,"fractional starts, denominator",N,":",len(L),"lists")
print("runs",cnt,"failures",bad)
