/* n bottles with integer capacities c[0..n-1], total n litres, contents multiples of 1/N, goal: one litre in each bottle.
   Uses only the definition of a pour. Computes the exact distance of every state to the goal.
   usage: bottles N c1 c2 ... cn        gcc -O2 -fopenmp bottles.c -o bottles
   Checks (prints FAIL lines): integer starts: upper bound 2k-[b1=0]; exact value 2k-[b1=0] under the large-capacity condition;
   for c=1..n the bounds 2n-k-1, 2n-k-2; generic fractional starts: distance >= 2n-k-3, and = 2n-3 for c=1..n, k=0.
   Prints the maximum by number k of empty bottles (integer starts / all starts). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n,N,c[16];long mul[16],tot;unsigned char*D;
static inline int dec(long s,int*x){int r=n*N;for(int i=0;i<n-1;i++){x[i]=s/mul[i]%(c[i]*N+1);r-=x[i];}x[n-1]=r;return r>=0&&r<=c[n-1]*N;}
int main(int ac,char**v){N=atoi(v[1]);n=ac-2;int std=1;for(int i=0;i<n;i++){c[i]=atoi(v[i+2]);if(c[i]>n)c[i]=n;if(atoi(v[i+2])!=i+1)std=0;}
 tot=1;for(int i=0;i<n-1;i++){mul[i]=tot;tot*=c[i]*N+1;}mul[n-1]=0;D=malloc(tot);memset(D,255,tot);long t=0;for(int i=0;i<n-1;i++)t+=N*mul[i];D[t]=0;
 for(int d=1;d<200;d++){long cnt=0;
 #pragma omp parallel for reduction(+:cnt) schedule(dynamic,65536) num_threads(4)
  for(long s=0;s<tot;s++)if(D[s]==255){int x[16];if(!dec(s,x))continue;int ok=0;
   for(int i=0;i<n&&!ok;i++)if(x[i])for(int j=0;j<n;j++)if(j!=i){int m=c[j]*N-x[j];if(m>x[i])m=x[i];if(!m)continue;long q=s-m*mul[i]+m*mul[j];if(__atomic_load_n(&D[q],__ATOMIC_RELAXED)==d-1){ok=1;break;}}
   if(ok){__atomic_store_n(&D[s],(unsigned char)d,__ATOMIC_RELAXED);cnt++;}}
  if(!cnt)break;}
 int mi[16],ma[16];memset(mi,255,sizeof mi);memset(ma,255,sizeof ma);long fail=0,un=0,gen=0,big=0;
 for(long s=0;s<tot;s++){int x[16];if(!dec(s,x))continue;int d=D[s],k=0,I=1,p=0,pi[16];for(int i=0;i<n;i++){if(x[i])pi[p++]=x[i];else k++;I&=x[i]%N==0;}
  if(d==255){un++;if(I)fail++;continue;}
  if(d>ma[k])ma[k]=d; int z=x[0]==0;
  if(std&&d>2*n-k-1&&k<n)fail++;
  if(I){if(d>mi[k])mi[k]=d;if(k&&d>2*k-z)fail++;if(d<k)fail++;if(std&&k&&!z&&d>2*n-k-2)fail++;
   int j=0,ok=1;for(int i=1;i<n;i++)if(!x[i]){j++;if(c[i]<n&&c[i]<k+j)ok=0;}if(ok&&k){big++;if(d!=2*k-z)fail++;}}
  else if(p>=2){int g=1;for(int m=1;m<(1<<p)-1&&g;m++){int w=0;for(int i=0;i<p;i++)if(m>>i&1)w+=pi[i];if(w%N==0)g=0;}if(g){gen++;if(d<2*n-k-3)fail++;if(std&&k==0&&d!=2*n-3)fail++;}}
 }
 int e=mi[0];for(int k=0;k<n;k++){int F;if(3*k<=2*n-2)F=2*k;else if(3*k==2*n-1)F=2*k-1;else F=2*n-k-1;if((k==n-1&&n>=3)||(n==4&&k==2)||(n==6&&k==4)||(n==7&&k==4))F--;if(mi[k]>e)e=mi[k];
  if(std?mi[k]!=F:(mi[k]<F&&!((n==4&&k==2)||(n==6&&k==4)||(n==7&&k==4)))){fail++;printf("  k=%d F=%d got %d\n",k,F,mi[k]);}}
 int G=n+n/3-1-(n==3||n==4||n==6);if(std?e!=G:e<G)fail++;
 int r=0;for(int k=0;k<n;k++)if(ma[k]>r)r=ma[k];
 printf("%s N=%d c=",fail?"FAIL":"ok",N);for(int i=0;i<n;i++)printf("%d ",c[i]);printf("| max int %d all %d | generic %ld large-cap %ld unreachable %ld | by k:",e,r,gen,big,un);for(int k=0;k<n;k++)printf(" %d/%d",mi[k],ma[k]);printf("\n");return fail!=0;}
