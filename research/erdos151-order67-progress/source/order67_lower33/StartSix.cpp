// Choose a proper four-colouring in which every connected triangle-free
// induced subgraph misses a colour. Check all K4-free graphs through order six.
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
using Graph = array<int,10>;
using Key = array<unsigned long long,10>;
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
    auto attempt=[&](auto& self,int i,int rem,array<int,10> m)->bool{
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
int main(){
 vector<Graph> gs(1);
 for(int n=1;n<=6;++n){
  gs=grow(gs,n,false); int fail=0,fail4=0;
  for(auto&g:gs){
   auto ok=[&](int cap){
    auto f=[&](auto&self,int i,array<int,4> sets,int used)->bool{
      if(i==n){
       if(used<=3)return true;
       for(int S=15;S<(1<<n);S++)
       if(card(S)<=cap&&(S&sets[0])&&(S&sets[1])&&(S&sets[2])&&(S&sets[3])&&no_triangle(g,S)){
         int u=S&-S,w=0;
         while(w!=u){w=u; for(int a=w;a;a&=a-1)u|=S&g[first(a)];}
         if(u==S)return false;
       }
       return true;
      }
      for(int j=0;j<=used&&j<4;j++)if(!(g[i]&sets[j])){
        sets[j]|=1<<i;if(self(self,i+1,sets,max(used,j+1)))return true;
        sets[j]^=1<<i;
      }
      return false;
    };
    return f(f,0,{},0);
   };
   if(!ok(7)){
    fail++;
    if(!ok(4))fail4++;
   }
  }
  assert(!fail);printf("%d %zu %d %d\n",n,gs.size(),fail,fail4);fflush(stdout);
 }
}
