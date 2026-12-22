// Nine-position checks for a prescribed two-edge path. Adapted from path18.cpp and inside8.cpp.
#include<bits/stdc++.h>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
constexpr int N=10;
int B(int i){return 1<<i;}
int c(int i){return __builtin_popcount(i);}
int low(int i){return __builtin_ctz(i);}
int g[N],h[N],r[N],d[N],forbidden[N];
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
bool trial(int a,int b,int c=-1,int d=-1){
 fill(h,h+N,-1);fill(r,r+N,0);h[a]=b;
 if(b>=0)r[a]|=B(b),r[b]|=B(a);
 if(c>=0){h[c]=d;if(d>=0)r[c]|=B(d),r[d]|=B(c);}
 return find(0);
}
bool tf(int m){for(int j=0;j<nt;j++){auto [a,b,c]=T[j];if((m&B(a))&&(m&B(b))&&(m&B(c)))return false;}return true;}

long num, skipped, mixed, middle, paths, heads, directed, joinCases, nearCases;

bool extended(int u, int A){
 g[9]=A;
 for(int t=A;t;t&=t-1)g[low(t)]|=B(9);
 int old=nt;
 for(int t=A;t;t&=t-1)for(int p=(t&(t-1))&g[low(t)];p;p&=p-1)T[nt++]={9,low(t),low(p)};
 bool ok=trial(9,u)||trial(u,9,9,-2);
 nt=old;
 for(int t=A;t;t&=t-1)g[low(t)]^=B(9);
 g[9]=0;
 return ok;
}

// R is K333 with the edge 01 missing in this labelling.
bool nearCase(int u){
 constexpr int near[9]={124,412,483,483,483,413,413,126,126};
 return u<2&&equal(g,g+9,near);
}
// In R the independent pair 7,8 is joined to the other seven positions.
bool joinedPair(int u){return u>=7&&g[7]==127&&g[8]==127;}

// a,b in S, c=u in R. First try a head in A=N_R(b). In the
// other cases try leaving u headless or moving b out of S.
bool blueManual(int u,int A,int z){
 for(int m=z&~r[u];m;m&=m-1){
  int i=low(m);
  if(h[i]>=0&&(A&B(h[i])))return false;
 }
 return true;
}
void adjacent(int u,int bad,bool headless){
 ++mixed;
 if(!bad&&headless)return;
 int non=511^g[u]^B(u);
 for(int z=bad;;z=(z-1)&bad){
  for(int q=non;;q=(q-1)&non){
   int A=z|q|B(u);
   if(tf(A)){
    bool ok=(trial(u,-2)&&blueManual(u,A,z))||extended(u,A);
    for(int i=z;!ok&&i;i&=i-1)
     ok=trial(u,-2,low(i),u)&&blueManual(u,A,z);
    if(!ok){
     assert(!z);
     if(nearCase(u))++nearCases;
     else {assert(joinedPair(u));++joinCases;}
    }
   }
   if(!q)break;
  }
  if(!z)break;
 }
}
// a in S and b,c in R. See Path18.
void directedCase(int b,int c){
 if(trial(c,b,b,-2))return;
 int good=0;
 for(int t=g[b]&~B(c);t;t&=t-1)
  if(trial(b,low(t),c,b))good|=t&-t;
 for(int A=0;A<512;A++)if((A&B(b))&&!(A&B(c))&&!(good&~A)&&tf(A)){
  bool ok=false;
  for(int t=A&g[b];t;t&=t-1)for(int m=g[c]&~B(b);m;m&=m-1)
   if(trial(b,low(t),c,low(m)))ok=true;
  assert(ok);
 }
}
// a,c in R, b in S. Check each possible row of b.
void endpoints(int x,int y){
 ++middle;
 if(trial(x,-2,y,-2))return;
 vector<pair<int,int>> vals;
 for(int i=-2;i<9;i++)if(i==-2||(i>=0&&(g[x]&B(i))))
  for(int j=-2;j<9;j++)if(j==-2||(j>=0&&(g[y]&B(j))))
   if(trial(x,i,y,j))vals.push_back({i<0?0:B(i),j<0?0:B(j)});
 for(int A=0;A<512;A++)if((A&B(x))&&(A&B(y))&&tf(A)){
  bool ok=false;
  for(auto [i,j]:vals)if(bool(A&i)==bool(A&j))ok=true;
  assert(ok);
 }
}
void inside(int x,int y,int z){
 ++paths;
 if(trial(x,y,z,y))return;
 forbidden[x]=forbidden[z]=B(y);forbidden[y]=B(x)|B(z);
 fill(h,h+N,-1);fill(r,r+N,0);
 assert(find(0));
 forbidden[x]=forbidden[y]=forbidden[z]=0;
}
void process(){
 ++num;nt=0;
 int E=0;
 for(int i=0;i<9;i++)for(int j=0;j<i;j++)if(g[i]&B(j)){
 E++;
 for(int m=g[i]&g[j]&(B(j)-1);m;m&=m-1)T[nt++]={i,j,low(m)};
 }
 if(E==27){++skipped;return;}
 assert(E<27);
 bool any=false;
 for(int u=0;u<9;u++){
  ++heads;
  bool headless=trial(u,-2);
  int targets=0;
  for(int t=g[u];t;t&=t-1){
   ++directed;
   if(trial(u,low(t)))targets|=t&-t;
   else directedCase(u,low(t));
  }
  any|=headless||bool(targets);
  adjacent(u,g[u]^targets,headless);
  // a,c in S, b=u in R. A possible split of the targets requires
  // the single near-tripartite case with u at the missing edge.
  if(!headless){
   for(int A=targets;;A=(A-1)&targets){
    if(tf(A|B(u))&&tf((targets^A)|B(u))){assert(nearCase(u));++nearCases;break;}
    if(!A)break;
   }
  }
  for(int v=0;v<u;v++)if(!(g[u]&B(v))){
   endpoints(u,v);
   for(int w=g[u]&g[v];w;w&=w-1)inside(u,low(w),v);
  }
 }
 assert(any);
}
void rec(int i){
 if(i==9){process();return;}
 int need=d[i]-c(g[i]);
 if(need<0)return;
 int mask=0;
 for(int j=i+1;j<9;j++){
 if(c(g[j])>=d[j])continue;
 int M=g[i]&g[j];
 bool ok=true;
 for(int q=M;q;q&=q-1)if(g[low(q)]&M){ok=false;break;}
 if(ok)mask|=B(j);}
 if(c(mask)<need)return;
 for(int m=mask;;m=(m-1)&mask){
 if(c(m)==need){
 bool ok=true;
 for(int j=i+1;j<9&&ok;j++){
 if(j>i+1&&d[j]==d[j-1]&&g[j]==g[j-1]&&(m&B(j))&&!(m&B(j-1)))ok=false;
 if(c(g[j])+((m>>j)&1)+9-i-2<d[j])ok=false;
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
 if(i==9){if(!(s%2)&&s<=54)rec(0);return;}
 for(int j=k;j<9;j++){d[i]=j;lists(i+1,j,s+j);}
}

int main(){
 lists(0,0,0);
 cout<<"graphs "<<num<<", Turan "<<skipped<<", headless trials "<<heads
     <<", arcs "<<directed<<", adjacent "<<mixed<<", middle "<<middle
     <<", interior "<<paths<<", near "<<nearCases<<", join "<<joinCases<<endl;
 assert(num==507453&&skipped==1);
}
