#include <algorithm>
#include <cassert>
#include <iostream>
#include <numeric>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
int N, V, d[11], g[11], T[7][8];
int B(int i){return 1<<i;}
int c(int i){return __builtin_popcount(i);}
int low(int i){return __builtin_ctz(i);}
int image[10];
// Embed a light vertex's neighbours into the i-th link.
bool place(int i,int a,int left,int mapped,int l){
 if(!a)return true;
 int x=low(a);
 int possible=left;
 for(int y=mapped;y;y&=y-1){
  int z=low(y);
  if(!(g[x]&B(z)))possible&=~T[i][image[z]];
  else if(l&B(x)||l&B(z))possible&=T[i][image[z]];
 }
 if(B(x)&l){
   for(int t=possible;t;t&=t-1)
     if(c(T[i][low(t)])>=4)possible^=B(low(t));
 }
 for(int t=possible;t;t&=t-1){
  image[x]=low(t);
  if(place(i,a^B(x),left^B(low(t)),mapped|B(x),l))return true;
 }
 return false;
}
// The mask l denotes exactly the vertices of degree eight in the union.
bool good(int l){
 for(int u=l;u;u&=u-1){
  int i=low(u);
  if(d[i]>8)return false;
  int p=g[i]&l;
  for(int z=p;z;z&=z-1){
    int j=low(z);
    if(c(g[j]&p)>1||c(g[j]&g[i])>3)return false;
  }
 }
 for(int u=l;u;u&=u-1){
   int i=low(u);
   bool ok=false;
   for(int k=0;k<7&&!ok;k++)
      ok=place(k,g[i],255,0,l);
   if(!ok)return false;
 }
 return true;
}

int bestE,bestK;
// Lower bound on the sum of the excesses inside S.
int minimum(int l){
 int e=N-c(l);
 for(int z=V^l;z;z&=z-1){
   int i=low(z),u=g[i]&l;
   int cap=0;
   for(int sub=u;sub;sub=(sub-1)&u){
     if(c(sub)<=6)continue;
     int r=g[low(sub)]&sub;
     if(!r)continue;
     bool bip=true;
     for(int v=sub;v&&bip;v&=v-1)
       if((g[low(v)]&sub)!=((r&B(low(v)))?(sub^r):r))bip=false;
     if(bip)cap=max(cap,c(sub)-6);
   }
   e+=cap;
 }
 return e;
}
void process(){
 int e=accumulate(d,d+N,0)/2;
 for(int h=0;h<=N;h++){
   if(8*N-2*e+2*h>=bestE&&8*N-2*e+h>=bestK)break;
   for(int l=V;l>=0;l--)if(c(l)==N-h&&good(l)){
     int excess=minimum(l);
     bestE=min(bestE,8*N-2*e+2*excess);
     bestK=min(bestK,8*N-2*e+excess);
   }
 }
}
// Complete upper-triangular row i for the chosen sorted degree sequence.
void rec(int i){
 if(i==N){process();return;}
 int need=d[i]-c(g[i]);
 if(need<0)return;
 int mask=0;
 for(int j=i+1;j<N;j++){
 if(c(g[j])>=d[j])continue;
 int M=g[i]&g[j];
 bool ok=true;
 for(int q=M;q;q&=q-1)if(g[low(q)]&M){ok=false;break;}
 if(ok)mask|=B(j);}
 if(c(mask)<need)return;
 for(int m=mask;;m=(m-1)&mask){
 if(c(m)==need){
 bool ok=true;
 for(int j=i+1;j<N&&ok;j++){
 if(j>i+1&&d[j]==d[j-1]&&g[j]==g[j-1]&&(m&B(j))&&!(m&B(j-1)))ok=false;
 if(c(g[j])+((m>>j)&1)+N-i-2<d[j])ok=false;
 }
 if(ok){
 g[i]|=m;
 for(int j=m;j;j&=j-1)g[low(j)]|=B(i);
 rec(i+1);
 g[i]^=m;
 for(int j=m;j;j&=j-1)g[low(j)]^=B(i);
 }
 }
 if(!m)break;
 }
}
void lists(int i,int k,int s){
 if(i==N){if(!(s%2)&&s<=2*(N*N/3)&&(8*N-s<bestE||8*N-s<bestK))rec(0);return;}
 for(int j=N-1;j>=k;j--){d[i]=j;lists(i+1,j,s+j);}
}
int main(){
 for(int j=0;j<7;j++){
   int n;
   assert(cin>>n && n==8);
   for(int k=0;k<8;k++)assert(cin>>T[j][k]);
 }
 for(N=1;N<=9;N++){
  V=B(N)-1;bestE=bestK=8*N;
  lists(0,0,0);
  cout<<N<<" "<<bestE<<" "<<bestK<<endl;
 }
}
