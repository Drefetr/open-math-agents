#include<bits/stdc++.h>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
constexpr int N=8, V=(1<<N)-1;
int B(int i){return 1<<i;}
int c(int i){return __builtin_popcount(i);}
int low(int i){return __builtin_ctz(i);}
int g[N],h[N],r[N],d[N];
struct Tri{int a,b,c;};
Tri T[85];int nt;
int forbidden[N];
bool find(int j){
 while(j<nt){
 auto [a,b,c]=T[j];
 if(!(r[a]&(B(b)|B(c)))&&!(r[b]&B(c)))break;
 ++j;}
 if(j==nt){
  int red[N]={};
  for(int x=0;x<N;++x)if(h[x]>=0){
      assert(g[x]&B(h[x]));red[x]|=B(h[x]);red[h[x]]|=B(x);
  }
  for(int x=0;x<N;x++)for(int y=0;y<x;y++)if(g[x]&B(y)){
      if(red[x]&B(y))assert(!(red[x]&red[y]));
      else{
          assert(!(g[x]&g[y]&~red[x]&~red[y]));
          if(h[x]<0||h[y]<0)continue;
          int m=B(x)|B(y)|B(h[x])|B(h[y]);
          bool good=false;
          for(int a=0;a<N;a++)if(m&B(a))for(int b=0;b<a;b++)
              if((m&B(b))&&(g[a]&B(b))&&(g[a]&g[b]&m))good=true;
          assert(good);
      }
  }
  return true;
 }

 auto [a,b,c]=T[j];
 for(int x:{a,b,c})if(h[x]==-1)for(int y:{a,b,c}){
 if((forbidden[x]&B(y))||x==y||(r[x]&r[y]))continue;
 bool ok=true;
 for(int m=g[x]&~g[y]&~B(y);m;m&=m-1){
 int w=low(m),z=h[w];
 if(z<0||z==x||z==y||g[x]&B(z))continue;
 ok=false;break;}
 if(!ok)continue;
 h[x]=y;r[x]|=B(y);r[y]|=B(x);
 if(find(j+1))return true;
 h[x]=-1;r[x]^=B(y);r[y]^=B(x);
 }
 return false;
}
int num=0,modes[2],fail[2];
void process(){
 ++num;nt=0;
 for(int i=0;i<N;i++)for(int j=0;j<i;j++)if(g[i]&B(j))
 for(int m=g[i]&g[j]&(B(j)-1);m;m&=m-1)T[nt++]={i,j,low(m)};

 for(int x=0;x<N;x++)for(int y=0;y<N;y++)if(g[x]&B(y))for(int z=0;z<x;z++)if((g[z]&B(y))&&!(g[x]&B(z))){
 ++modes[0];
 fill(h,h+N,-1);fill(r,r+N,0);h[x]=y;h[z]=y;r[y]=B(x)|B(z);r[x]=B(y);r[z]=B(y);
 if(find(0))continue;
 fill(h,h+N,-1);fill(r,r+N,0);forbidden[x]=forbidden[z]=B(y);forbidden[y]=B(x)|B(z);
 if(!find(0)){++fail[0];cout<<x<<" "<<y<<" "<<z<<": ";for(int a:g)cout<<a<<" ";cout<<endl;}
 forbidden[x]=forbidden[y]=forbidden[z]=0;
 }
}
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
 if(i==N){if(!(s%2)&&s<=54)rec(0);return;}
 for(int j=k;j<N;j++){d[i]=j;lists(i+1,j,s+j);}
}
int main(){lists(0,0,0);cerr<<num<<" "<<modes[0]<<" "<<modes[1]<<" "<<fail[0]<<" "<<fail[1]<<endl;assert(!fail[0]);}
