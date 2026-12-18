// Triple extension and dense graph checks. C++17.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <vector>
using namespace std;
using Graph = array<int,16>;
using Key = array<unsigned long long,16>;
int card(int s){return __builtin_popcount(s);}
int first(int s){return __builtin_ctz(s);}
bool independent(const Graph& g,int s){
    for(int a=s;a;a&=a-1)if(g[first(a)]&s)return false;
    return true;
}
bool no_triangle(const Graph& g,int s){
    for(int a=s;a;a&=a-1)if(!independent(g,g[first(a)]&s))return false;
    return true;
}
bool iso(const Graph& g,const Graph& f,int n){
    auto attempt=[&](auto& self,int i,int rem,array<int,16> m)->bool{
        if(i==n)return true;
        for(int q=rem;q;q&=q-1){
            int j=first(q);
            if(card(g[i])!=card(f[j]))continue;
            bool ok=true;
            for(int k=0;k<i;k++)if(((g[i]>>k)^(f[j]>>m[k]))&1)ok=false;
            if(!ok)continue;
            m[i]=j;
            if(self(self,i+1,rem^(1<<j),m))return true;
        }
        return false;
    };
    return attempt(attempt,0,(1<<n)-1,{});
}
vector<Graph> grow(const vector<Graph>& old,int n,bool links){
    map<Key,vector<Graph>> groups;
    vector<Graph> out;
    for(auto& f:old)for(int s=0;s<(1<<(n-1));s++){
        if(!(links?independent(f,s):no_triangle(f,s)))continue;
        Graph g=f;
        g[n-1]=s;
        for(int a=s;a;a&=a-1)g[first(a)]|=1<<(n-1);
        Key key{};
        for(int i=0;i<n;i++)for(int a=g[i];a;a&=a-1)
            key[i]+=1ull<<(4*card(g[first(a)]));
        sort(key.begin(),key.end());
        auto& group=groups[key];
        if(any_of(group.begin(),group.end(),[&](const Graph& p){return iso(g,p,n);}))continue;
        group.push_back(g);
        out.push_back(g);
    }
    return out;
}
bool colourable(const Graph& g,int n){
 auto f=[&](auto& self,int rest,array<int,4> pt,int used)->bool{
  if(!rest)return true;
  int best=first(rest),score=-1;
  for(int q=rest;q;q&=q-1){
   int j=first(q),s=card(g[j]);
   for(int a=0;a<used;a++)if(pt[a]&g[j])s+=16;
   if(s>score)score=s,best=j;
  }
  for(int k=0;k<4&&k<=used;k++)if(!(pt[k]&g[best])){
   auto p=pt;p[k]|=1<<best;
   if(self(self,rest^(1<<best),p,max(k+1,used)))return true;
  }
  return false;
 };
 return f(f,(1<<n)-1,{},0);
}
long long generated;
// Minimum-degree root v is last. X=N(v), Y is the remaining r-set.
// Extend by choosing each Y-to-X neighbourhood, checking minimum degrees
// and excluding triangles in each newly inserted Y vertex's earlier link.
void test(const Graph& X,const Graph& Y,int d,int r){
 int n=d+1+r;
 Graph g{};
 for(int i=0;i<d;i++){
  if(card(X[i])+1+r<d)return;
  g[i]=X[i]|(1<<(d+r));g[d+r]|=1<<i;
 }
 vector<int> opts[16];
 for(int i=0;i<r;i++){
  g[i+d]=Y[i]<<d;
  for(int s=0;s<(1<<d);s++)if(card(s)+card(Y[i])>=d)opts[i].push_back(s);
 }
 auto rec=[&](auto& self,int i,Graph h)->void{
  for(int j=0;j<d;j++)if(card(h[j])+r-i<d)return;
  if(i==r){
   generated++;
   assert(colourable(h,n));
   return;
  }
  for(int s:opts[i]){
   int nb=h[i+d]&((1<<(i+d))-1);
   if(!no_triangle(h,nb|s))continue;
   Graph q=h;
   for(int j=s;j;j&=j-1)q[first(j)]|=1<<(i+d);
   q[i+d]|=s;
   self(self,i+1,q);
  }
 };
 rec(rec,0,g);
}
// Three chord masks a,b,c must cover all edges. A spoke at position i
// has the bit chosen at i in each of three spoke masks s,t,u. The first
// two masks are tried directly. cost[c][missing] minimizes |u| among
// legal masks containing all positions missing from s and t.
long long triples;
int ext(const Graph& g,int n){
 int full=(1<<n)-1;
 long long before=triples;
 vector<int> E;
 for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(g[i]>>j&1)E.push_back((1<<i)|(1<<j));
 int e=(1<<E.size())-1;
 vector<vector<int>> options(e+1),cost(e+1,vector<int>(full+1,999));
 for(int a=0;a<=e;a++){
  for(int s=0;s<=full;s++){
   bool ok=true;
   for(int j=0;j<(int)E.size();j++){
    int k=card(E[j]&s)+((a>>j)&1);
    if(k==0||k==3){ok=false;break;}
   }
   if(ok){options[a].push_back(s);cost[a][s]=card(s);}
  }
  for(int i=1;i<=full;i<<=1)for(int s=0;s<=full;s++)cost[a][s]=min(cost[a][s],cost[a][s|i]);
 }
 int worst=0;
 for(int a=0;a<=e;a++)for(int b=a;b<=e;b++){
  int ab=a|b;
  for(int v=ab;;v=(v-1)&ab){
   int c=(e^ab)|v;
   if(c<b)break;
   triples++;
   int best=999;
   for(int s:options[a])for(int t:options[b])best=min(best,card(s)+card(t)+cost[c][full^(s|t)]-n);
   if(best>worst)worst=best;
   assert(best<=(n<=3?0:n/2));
   if(v==0)break;
  }
 }
 // Burnside count for unordered triples of masks covering all edges.
 long long identity=1,transposition=1;
 for(size_t i=0;i<E.size();i++){identity*=7;transposition*=3;}
 assert(6*(triples-before)==identity+3*transposition+2);
 return worst;
}
int main(){
 vector<Graph> X[10],Y[5];
 X[0].push_back({});Y[0].push_back({});
 for(int i=1;i<=8;i++)X[i]=grow(X[i-1],i,true);
 for(int i=1;i<=4;i++)Y[i]=grow(Y[i-1],i,false);
 for(int n=1;n<=6;n++){
  int bound=n<=3?0:n/2;
  triples=0;
  for(auto& x:X[n])assert(ext(x,n)<=bound);
  printf("Triangle-free order %d representatives %zu sorted triples %lld surplus at most %d\n",n,X[n].size(),triples,bound);
 }
 for(int n=11;n<=12;n++)for(int d=n-5;d<=2*n/3;d++){
  generated=0;
  int r=n-1-d;
  for(auto& x:X[d])for(auto& y:Y[r])test(x,y,d,r);
  printf("K4-free order %d minimum degree %d checked %lld\n",n,d,generated);
 }
}
