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
 vector<Graph> graphs(1);
 for(int i=1;i<=8;i++)graphs=grow(graphs,i,true);
 const int C[9]={303,289,275,261,250,237,225,213,201}; // 66-b-i for b=5
 int nGraphs=0,n994=0,n996=0;
 for(auto &g:graphs){
  int k=0,l=0,mn=10;
  for(int i=1;i<256;i++)if(independent(g,i))k=max(k,card(i));
  vector<int>A;
  for(int i=0;i<8;i++){
   mn=min(mn,card(g[i]));
   for(int j=0;j<i;j++)if(g[i]>>j&1)A.push_back((1<<i)|(1<<j));
  }
  l=A.size();
  if(k>4||l<10||mn<2)continue;
  int K=(1<<l)-1;
  int hit[256]={};
  for(int i=0;i<256;i++)for(int j=0;j<l;j++)if(i&A[j])hit[i]|=1<<j;
  int nonex=0;
  map<int,int> top;
  for(int r=0;r<(1<<(l-1));r++){
   int b=K^r;
   bool valid=true;
   for(int i=0;i<256;i++)if(!(r&~hit[i])&&!(b&~hit[255^i])){valid=false;break;}
   if(!valid)continue;
   int p=-999,q=-999;
   for(int i=0;i<128;i++){
    int cut=hit[i]&hit[255^i];
    int rt=card(i);
    if(rt!=4)continue;
    int z=C[rt]+C[8-rt]-l+card(cut);
    if(!(r&~cut))p=max(p,z);
    if(!(b&~cut))q=max(q,z);
   }
   assert(p>=0 && q>=0);
   assert(p+q==994 || p+q==996);
   if(p+q==994){
    assert(k==3 && l==12);
    n994++;
   } else n996++;
   nonex++;top[p+q]++;
  }
  if(nonex){
   nGraphs++;
   printf("k=%d l=%d nonex=%d ",k,l,nonex);
   for(int i=0;i<8;i++)printf("%d ",g[i]);
   for(auto [p,j]:top)printf(" [%d %d]",p,j);
   printf("\n");
  }
 }
 assert(nGraphs==7 && n994==1 && n996==88);
 printf("%d graphs, %d score 994, %d score 996\n",nGraphs,n994,n996);
}
