// reverse BFS; caps c[i]*N, total n*N, goal all N.  usage: bfs N c1..cn
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64; typedef unsigned char u8;
#define MX 16
int n,N,T,c[MX]; u64 cnt[MX+1][400]; u64 *pre[MX]; // pre[i][r*(W)+v] = # states with smaller value at i given remaining r
int W;
static inline u64 rnk(const int*b){u64 s=0;int r=T;for(int i=0;i<n;i++){s+=pre[i][r*W+b[i]];r-=b[i];}return s;}
static void unrank(u64 s,int*b){int r=T;for(int i=0;i<n;i++){int v=0;while(v<c[i]&&v<r&&pre[i][r*W+v+1]<=s&&cnt[i+1][r-v-1]+0>=0){ if(pre[i][r*W+v+1]>s)break; v++;} 
  // skip back over zero-count values
  while(cnt[i+1][r-v]==0)v--; b[i]=v;s-=pre[i][r*W+v];r-=v;}}
int main(int ac,char**av){N=atoi(av[1]);n=ac-2;for(int i=0;i<n;i++)c[i]=N*atoi(av[i+2]);T=n*N;W=T+2;
 for(int i=0;i<n;i++)if(c[i]>T)c[i]=T;
 memset(cnt,0,sizeof cnt);cnt[n][0]=1;
 for(int i=n-1;i>=0;i--){pre[i]=calloc((T+1)*(u64)W,8);for(int r=0;r<=T;r++){u64 s=0;for(int v=0;v<=T+1;v++){pre[i][r*W+v]=s;if(v<=c[i]&&v<=r)s+=cnt[i+1][r-v];}cnt[i][r]=s;}}
 u64 S=cnt[0][T];u8*d=malloc(S);memset(d,255,S);
 int g[MX];for(int i=0;i<n;i++)g[i]=N;u64 gr=rnk(g);d[gr]=0;
 { int t[MX];unrank(gr,t);if(memcmp(t,g,n*sizeof(int))){puts("unrank bug");return 1;} }
 int lev=0;u64 found=1;
 while(1){u64 nw=0;
  #pragma omp parallel for schedule(dynamic,4096) reduction(+:nw) num_threads(4)
  for(u64 s=0;s<S;s++)if(d[s]==lev){int b[MX];unrank(s,b);
   for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(x!=y&&(b[x]==0||b[y]==c[y])){int m=b[y]<c[x]-b[x]?b[y]:c[x]-b[x];int bx=b[x],by=b[y];
     for(int a=1;a<=m;a++){b[x]=bx+a;b[y]=by-a;u64 q=rnk(b);if(d[q]==255){u8 e=255;if(__atomic_compare_exchange_n(&d[q],&e,(u8)(lev+1),0,__ATOMIC_RELAXED,__ATOMIC_RELAXED))nw++;}}
     b[x]=bx;b[y]=by;}}
  if(!nw)break;found+=nw;lev++;}
 // statistics
 int Mx[MX][3];u64 ct[MX],top=0;memset(ct,0,sizeof ct);for(int i=0;i<MX;i++)Mx[i][0]=Mx[i][1]=Mx[i][2]=-1;
 for(u64 s=0;s<S;s++){int b[MX];unrank(s,b);int k=0;for(int i=0;i<n;i++)k+=b[i]==0;ct[k]++;int dd=d[s]==255?999:d[s];if(dd>Mx[k][0])Mx[k][0]=dd;if(d[s]==lev)top++;
   // generic?
   if(N>1&&k<=n-2){int p=0,v[MX];for(int i=0;i<n;i++)if(b[i])v[p++]=b[i];int ok=1;for(int m=1;m<(1<<p)-1&&ok;m++){int q=0;for(int i=0;i<p;i++)if(m>>i&1)q+=v[i];if(q%N==0)ok=0;}
     if(ok){if(dd>Mx[k][1])Mx[k][1]=dd;if(Mx[k][2]<0||dd<Mx[k][2])Mx[k][2]=dd;}}}
 printf("n=%d N=%d caps",n,N);for(int i=0;i<n;i++)printf(" %s",av[i+2]);
 printf(" states=%llu reach=%llu max=%d nmax=%llu | k:max",S,found,lev,top);for(int k=0;k<n;k++)printf(" %d:%d",k,Mx[k][0]);
 if(N>1){printf(" | generic min..max:");for(int k=0;k<=n-2;k++)if(Mx[k][1]>=0)printf(" %d:%d..%d(lb %d)",k,Mx[k][2],Mx[k][1],2*n-k-3);}
 puts("");return 0;}
