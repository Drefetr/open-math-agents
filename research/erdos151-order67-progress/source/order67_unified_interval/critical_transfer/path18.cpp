#include<bits/stdc++.h>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
constexpr int N=9, V=(1<<N)-1;
int B(int i){return 1<<i;}
int c(int i){return __builtin_popcount(i);}
int low(int i){return __builtin_ctz(i);}
int g[N],h[N],r[N],d[N];
struct Tri{int a,b,c;};
Tri T[85];int nt;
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
 if(x==y||(r[x]&r[y]))continue;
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
bool trial(int a,int b,int c=-1,int d=-1){
 fill(h,h+N,-1);fill(r,r+N,0);h[a]=b;
 if(b>=0)r[a]|=B(b),r[b]|=B(a);
 if(c>=0){h[c]=d;if(d>=0)r[c]|=B(d),r[d]|=B(c);}
 return find(0);
}
bool tf(int m){for(int j=0;j<nt;j++){auto [a,b,c]=T[j];if((m&B(a))&&(m&B(b))&&(m&B(c)))return false;}return true;}
int special=0;
void handle(int i,int j){
int s=0;for(int x:g)s+=c(x);if(s==54)return;
 int D=0,B1=0;
 if(j<0){
  int ok=0;for(int t=g[i];t;t&=t-1){int z=low(t);if(trial(i,z))ok|=B(z);}
  for(int A=0;A<=V;A++)if((A&~ok)==0&&tf(A|B(i))&&tf((ok^A)|B(i)))B1++;
 }else{
  if(!trial(j,i,i,-2)){
   int K=0;for(int t=g[i]&~B(j);t;t&=t-1){int z=low(t);if(trial(i,z,j,i))K|=B(z);}
   for(int A=0;A<=V;A++)if((A&B(i))&&!(A&B(j))&&!(K&~A)&&tf(A)){
    int ok=0;
    for(int z=A&g[i];z;z&=z-1)for(int m=g[j]&~B(i);m;m&=m-1)if(trial(i,low(z),j,low(m)))ok++;
    if(!ok)D++;
   }
  }
 }

assert(!D);
if(B1){
    ++special;
    bool found=false;
    for(int z=0;z<N;z++)if(z!=i&&!(g[i]&B(z))){
        int M=g[z];
        for(int a=M;a;a=(a-1)&M)if(c(a)==3&&c(M^a)==3){
            bool ok=true;
            for(int t=a;t;t&=t-1)if((g[low(t)]&(M^a))!=(M^a))ok=false;
            if(ok)found=true;
        }
    }
    assert(found);
}
}
int num=0,modes[2],fail[2];
void process(){
 ++num;nt=0;
 for(int i=0;i<N;i++)for(int j=0;j<i;j++)if(g[i]&B(j))
 for(int m=g[i]&g[j]&(B(j)-1);m;m&=m-1)T[nt++]={i,j,low(m)};
 for(int i=0;i<N;i++){
 for(int j=-1;j<N;j++)if(j<0||g[i]&B(j)){
 fill(h,h+N,-1);fill(r,r+N,0);h[i]=j<0?-2:j;if(j>=0)r[i]=B(j),r[j]=B(i);
 modes[j>=0]++;
 if(!find(0)){
 fail[j>=0]++;handle(i,j);
 }
 }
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
int main(){lists(0,0,0);cerr<<num<<" "<<modes[0]<<" "<<modes[1]<<" "<<fail[0]<<" "<<fail[1]<<" "<<special<<endl;}
