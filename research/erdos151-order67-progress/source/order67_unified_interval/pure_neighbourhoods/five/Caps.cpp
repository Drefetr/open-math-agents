#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>

#include <iostream>
#include <vector>
#include <unordered_map>
#include <utility>
#ifdef NDEBUG
#error Run this verifier with assertions enabled
#endif
// Enumerate K4-saturated graphs whose largest triangle-free vertex
// subset has order at most k. The proof in Caps.md explains completeness.
// n denotes parent order. The new vertex has index n.
using namespace std;
using M=unsigned int;
constexpr int MAXN=16;
using Graph=array<M,MAXN>;
int n, k;
M B(int i){return 1u<<i;}
int wt(M z){return __builtin_popcount(z);}
int ix(M z){return __builtin_ctz(z);}
#define EACH(x,m) for(M rem##x=(m),x;rem##x && ((x=ix(rem##x)),true);rem##x&=rem##x-1)
bool has_edge(const Graph &g, M s){
 EACH(i,s) if (g[i]&s) return true;
 return false;
}
// Can "chosen" be extended to a triangle-free set by "target"
// more vertices? Try every choice of the first additional vertex.
bool tfbig(const Graph &g, M choices, int target, M chosen){
 if(target<=0) return true;
 while(wt(choices)>=target){
  int i=ix(choices);choices &= choices-1;
  M joint=g[i]&chosen;
  if (has_edge(g,joint)) continue;
  M rest=choices;
  EACH(j,joint) rest&=~(g[j]&g[i]);
  if (tfbig(g,rest,target-1,chosen|B(i)))return true;
 }
 return false;
}
// Hashes only select candidates for explicit bijection checks.
uint64_t mix(uint64_t x){
 x = (x^(x>>30))*0xbf58476d1ce4e5b9ULL;
 x = (x^(x>>27))*0x94d049bb133111ebULL;
 return x^(x>>31);
}
using Labels=array<uint64_t,MAXN>;
uint64_t partition(const Graph&g, Labels&lab){
 for(int i=0;i<=n;++i)lab[i]=wt(g[i]);
 for(int r=0;r<4;++r){
  Labels q{};
  for(int i=0;i<=n;++i){
   uint64_t val=123*mix(3+lab[i]);
   EACH(j,g[i]) val+=mix(lab[j]+1);
   q[i]=mix(val);
  }
  lab=q;
 }
 uint64_t h=0;
 for(int i=0;i<=n;++i)h+=lab[i];
 return h;
}
bool iso(const Graph&g,const Graph&h, Graph&avail, M todo){
 if(!todo)return true;
 int v=ix(todo);
 EACH(i,todo) if(wt(avail[i])<wt(avail[v]))v=i;
 todo^=B(v);
 EACH(i,avail[v]){
  Graph t=avail;
  bool good=true;
  EACH(w,todo){
   if(g[v]&B(w)) t[w]&=h[i];
   else t[w]&=~(h[i]|B(i));
   if(!t[w]){good=false;break;}
  }
  if(good&&iso(g,h,t,todo))return true;
 }
 return false;
}
unordered_map<uint64_t,vector<int>> buckets;
vector<Graph> next_gen;

void put(const Graph&g){

 Labels lab{};
 auto &vec=buckets[partition(g,lab)];
 for (int index:vec){
  const Graph&h=next_gen[index];
  Labels ll{}; partition(h,ll);
  Graph avail{};
  for(int i=0;i<=n;++i)for(int j=0;j<=n;++j) if(lab[i]==ll[j])avail[i]|=B(j);
  if(iso(g,h,avail,B(n+1)-1))return;
 }
 vec.push_back(next_gen.size());next_gen.push_back(g);
}
void test(Graph &g,M S){
 int d=wt(S);
 EACH(i,S)if(wt(g[i])<d||wt(g[i])>k)return;
 EACH(i,B(n+1)-1){
  M miss=(B(n+1)-1)&~(g[i]|(B(i+1)-1));
  EACH(j,miss) if(!has_edge(g,g[i]&g[j]))return;
 }
 if(tfbig(g,B(n+1)-1,k+1,0))return;
 put(g);
}
// Branch on the first live triangle's first deleted edge.
void carve(Graph&g,M S,Graph&keep){
 EACH(i,S){
  M st=S&g[i]&~(B(i+1)-1);
  EACH(j,st){
   M rest=st&g[j]&~(B(j+1)-1);
   if(!rest)continue;
   M l=ix(rest);
   int a[3]={(int)i,(int)j,(int)l};
   Graph old=keep;
   for(int f=0;f<3;++f){
    int u=a[f],w=a[(f+1)%3];
    if(keep[u]&B(w))continue;
    if(wt(g[u])>wt(S)&&wt(g[w])>wt(S)){
     g[u]^=B(w);g[w]^=B(u);
     carve(g,S,keep);
     g[u]^=B(w);g[w]^=B(u);
    }
    keep[u]|=B(w);keep[w]|=B(u);
   }
   keep=old; return;
  }
 }
 test(g,S);
}
vector<vector<M>> bysize;
void extend(const Graph&P){
 int delta=n;
 M maxed=0,bottom=0;
 for(int i=0;i<n;++i){
  int d=wt(P[i]);if(d>=k)maxed|=B(i);
  if(d<delta){delta=d;bottom=0;}
  if(d==delta)bottom|=B(i);
 }
 M all=B(n)-1;
 for(int d=2;d<=min(k,delta+1);++d){
  if(2*(n-d)>d*(k-2))continue;
  for(M S:bysize[d]){
   if(d==delta+1 && (S&bottom)!=bottom) continue;
   bool good=true;
   EACH(i,all^S)if(!has_edge(P,S&P[i])){good=false;break;}
   if(!good)continue;
   EACH(i,S&maxed)if(!has_edge(P,S&P[i])){good=false;break;}
   if(!good)continue;

   Graph g=P, keep{};g[n]=S;
   EACH(i,S)g[i]|=B(n);
   carve(g,S,keep);
  }
 }
}
int minedges;
// At order 14 the cap-seven graphs are sparse enough for an exact
// branch on removable edges. A newly created eight-set needs both
// endpoints of the edge just removed.
void weaken(Graph&g,const vector<pair<int,int>>&live,int m){
 if(m-(int)live.size()>=minedges)return;
 minedges=min(minedges,m);
 vector<pair<int,int>> options;
 for(auto [u,v]:live){
  g[u]^=B(v); g[v]^=B(u);
  if(!tfbig(g,(B(n+1)-1)^B(u)^B(v),k-1,B(u)|B(v)))
   options.push_back({u,v});
  g[u]^=B(v);g[v]^=B(u);
 }
 while(m-(int)options.size()<minedges){
  auto [u,v]=options.back();options.pop_back();
  g[u]^=B(v);g[v]^=B(u);
  weaken(g,options,m-1);
  g[u]^=B(v);g[v]^=B(u);
 }
}
// Independently check a terminal witness by all subsets.
void witness(const Graph&g){
 for(int i=0;i<n;++i){
  assert(!(g[i]&B(i)));
  EACH(j,g[i]){
   assert(j<(unsigned)n && (g[j]&B(i)));
   assert(!has_edge(g,g[i]&g[j]));
  }
 }
 for(M s=0;s<B(n);++s)if(wt(s)==k+1){
  bool triangle=false;
  EACH(i,s)if(has_edge(g,s&g[i]))triangle=true;
  assert(triangle);
 }
}
unsigned long long checks18[3]{};
int counter=0;
bool tri(const Graph&g,M s){
 EACH(i,s) if(has_edge(g,g[i]&s))return true;
 return false;
}
// D has order 14 and triangle-free cap seven. I is independent
// in D. Every vertex of I sees the root and at least one of
// three omitted link vertices, so it must be eligible.
void solve18(const Graph&g){
 ++counter;
 M all=B(14)-1, eligible=0, few=0;
 EACH(i,all){if(wt(g[i])<=6)eligible|=B(i);if(wt(g[i])<=5)few|=B(i);}
 assert(wt(few)<=1);
 if(wt(eligible)<3)return;
 vector<M> tf7, candidates;
 for(M s=1;s<=all;++s)if(wt(s)<=7&&!tri(g,s)){
  candidates.push_back(s);if(wt(s)==7)tf7.push_back(s);
 }
 for(M I=eligible;I;I=(I-1)&eligible){
  if(wt(I)<3||has_edge(g,I))continue;
  assert(wt(I)<=4);
  ++checks18[0];
  M unit=I&~few;
  EACH(i,all)if(wt(g[i])==7)unit|=B(i);
  vector<M> good;
  // Trial neighbours in D of a single omitted link vertex.
  for(M s:candidates){
   M J=s&I;
   if(!J)continue;
   bool ok=true;
   for(M q:tf7)if(!(q&J)&&!has_edge(g,q&s)){ok=false;break;}
   if(ok)good.push_back(s);
  }
  checks18[1]+=good.size();
  // Vertices in unit have room for at most one of the three.
  for(int a=0;a<(int)good.size();a++)for(int b=a;b<(int)good.size();b++){
   M s=good[a],t=good[b];
   if(s&t&unit)continue;
   ++checks18[2];
   assert(false);  // No compatible pair.
  }
 }
}
int found=0,total=0,sol[16]={},can2=0;
void extensions(Graph&g,const vector<pair<int,int>>&live){
 int t=n+1;
 if(k==7){ ++total; solve18(g); }
 else assert(k==6 && t==12);

 // A possible additional neighbourhood must hit every triangle-free
 // k-set. Spokes that are bare must be isolated in the link.
 M liveMask=0;
 for(int i=0;i<t;++i) if(wt(g[i])<k)liveMask|=B(i);
 vector<M> choices;
 for(M s=liveMask;s;s=(s-1)&liveMask) {
    if(wt(s)>k) continue;
    bool ok=true;
    EACH(i,s)if(has_edge(g,g[i]&s)){ok=false;break;}
    if(!ok)continue;
    if(tfbig(g,(B(t)-1)^s,k,0))continue;

    M free=0;
    EACH(i,s)if(!(g[i]&s))free|=B(i);
    for (M q=free;;q=(q-1)&free){
      g[t]=s;
      EACH(i,s)g[i]|=B(t);
      if (!tfbig(g,(B(t)-1)^q,k,B(t))) {assert(k==7 && q==s); ++sol[wt(q)];}
      EACH(i,s)g[i]^=B(t);
      g[t]=0;
      if(!q)break;
    }
    // For two new vertices, include the repeated choice too.
    if(k==6)continue;
    choices.push_back(s);
    for(M a:choices){
      bool both=true;
      EACH(i,a&s)if(wt(g[i])>5)both=false;
      if(both && (!tfbig(g,(B(t)-1)&~(a|s),6,0) || !(a&s)))++can2;
    }
 }
 if(k==7)found+=(!choices.empty());
 // Unlike weaken(), visit every feasible subgraph.
 vector<pair<int,int>> options;
 for(auto [u,v]:live){
  g[u]^=B(v); g[v]^=B(u);
  if(!tfbig(g,(B(n+1)-1)^B(u)^B(v),k-1,B(u)|B(v)))
   options.push_back({u,v});
  g[u]^=B(v);g[v]^=B(u);
 }
 while(!options.empty()){
  auto [u,v]=options.back();options.pop_back();
  g[u]^=B(v);g[v]^=B(u);
  extensions(g,options);
  g[u]^=B(v);g[v]^=B(u);
 }
}
// In a cap-eight residual the presence of a bare-free D of order
// 18 excludes two additional vertices. See the order-20 test in Caps.md.
unsigned long long twenty[4]{};
bool independent20(const Graph&g,M s,int size){
 if(!size)return true;
 while(wt(s)>=size){
  int i=ix(s);
  s^=B(i);
  if(independent20(g,s&~g[i],size-1))return true;
 }
 return false;
}
void outside20(const Graph&g,M contacts,M bare,M core,int u,int v){
 // The common cycle neighbour of u,v has five neighbours in core.
 for(M p=core;p;p=(p-1)&core){
  if(wt(p)!=5||tri(g,p)||!has_edge(g,p&contacts))continue;
  if(independent20(g,core&~(p|bare),3))continue;
  bool fit=true;
  for(M q=core;q;q=(q-1)&core){
   if(wt(q)==7&&!tri(g,q)&&!has_edge(g,q&p)){fit=false;break;}
  }
  if(!fit)continue;
  ++twenty[3];
  // Both intersections must be independent by K4-freeness.
  assert(has_edge(g,g[u]&p)||has_edge(g,g[v]&p));
 }
}
void small20(const Graph&g){
 ++twenty[0];
 M all=B(13)-1;
 for(int i=0;i<13;i++)for(int j=0;j<i;j++){
  M bare=B(i)|B(j);
  if((g[i]&B(j))||independent20(g,all^bare,4))continue;
  M choices=all&~(bare|g[i]|g[j]);
  for(M cycle=choices;cycle;cycle=(cycle-1)&choices){
   if(wt(cycle)!=5)continue;
   bool good=true;
   EACH(x,cycle)if(wt(g[x]&cycle)!=2)good=false;
   if(!good)continue;
   ++twenty[1];
   M contacts=bare|cycle;
   M rest=all^contacts;
   EACH(u,rest)if(wt(g[u])==5)EACH(v,rest&(B(u)-1)){
    if(wt(g[v])!=5||(g[u]&B(v)))continue;
    ++twenty[2];
    outside20(g,contacts,bare,all^B(u)^B(v),u,v);
   }
  }
 }
}
void visit20(Graph&g,const vector<pair<int,int>>&live,int m){
 if(m-(int)live.size()>31)return;
 if(m<=31)small20(g);
 vector<pair<int,int>> options;
 for(auto [u,v]:live){
  g[u]^=B(v);g[v]^=B(u);
  if(!tfbig(g,(B(13)-1)^B(u)^B(v),6,B(u)|B(v)))options.emplace_back(u,v);
  g[u]^=B(v);g[v]^=B(u);
 }
 while(!options.empty()&&m-(int)options.size()<=31){
  auto [u,v]=options.back();options.pop_back();
  g[u]^=B(v);g[v]^=B(u);
  visit20(g,options,m-1);
  g[u]^=B(v);g[v]^=B(u);
 }
}
int main(){
 constexpr int limit[]={0,0,0,4,7,9,12,14};
 for(k=3;k<=7;++k){
  vector<Graph> curr(1);
  curr[0][0]=B(1);curr[0][1]=B(0);
  cout<<"cap "<<k<<", classes from order 3";
  for(n=2;n<=limit[k];++n){
   bysize.assign(n+1,{});
   for(M s=0;s<B(n);++s)bysize[wt(s)].push_back(s);
   next_gen.clear();buckets.clear();
   for(auto &g:curr)extend(g);
   cout<<" "<<next_gen.size();
   if(n==limit[k]){
    assert(next_gen.empty());
    witness(curr.at(0));
    cout<<endl<<"maximum "<<n<<", adjacency masks";
    for(int i=0;i<n;++i)cout<<" "<<curr[0][i];
    cout<<endl;
    break;
   }
   assert(!next_gen.empty());
   if((k==7 && (n==12 || n==13)) || (k==6 && n==11)){
    if(k==7 && n==13)assert(next_gen.size()==48);
    minedges=100;
    for(auto &g:next_gen){
     vector<pair<int,int>> edges;
     for(int i=0;i<=n;++i)EACH(j,g[i]&(B(i)-1))edges.emplace_back(i,j);
     weaken(g,edges,edges.size());
     if(k==7 && n==12)visit20(g,edges,edges.size());
     if(n!=12) extensions(g,edges);
    }
    assert(minedges==(n==13 ? 45 : 30));
   }
   curr.swap(next_gen);
  }
 }
 assert(twenty[0]==65 && twenty[1]==600 && twenty[2]==4200 && twenty[3]==8400);
 cout<<"Order 20 test";for(auto c:twenty)cout<<" "<<c;cout<<endl;
 assert(counter==215 && checks18[0]==270 && checks18[1]==682 && checks18[2]==0);
 cout<<"Order 18 test, residuals "<<counter<<", independent sets "<<checks18[0]
     <<", single rows "<<checks18[1]<<", compatible pairs "<<checks18[2]<<endl;
 assert(total==215 && found==67 && can2==0);
 for(int i=0;i<=7;++i)assert(sol[i]==(i==4?3:0));
 cout<<"14-vertex visits "<<total<<", admitting a contact set "<<found<<endl;
 cout<<"Single extensions by number of bare spokes";
 for(int i=0;i<=7;++i)cout<<" "<<sol[i];
 cout<<endl<<"Possible double extensions "<<can2<<endl;
 cout<<"Minimum edges on 12 at cap 6 and 13 at cap 7 = 30. No cap-six extensions of 12."<<endl;
 cout<<"Minimum edges on 14 vertices at cap 7 = "<<minedges<<endl;
}
