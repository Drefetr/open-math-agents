#include <algorithm>
#include <array>
#include <vector>
#include <set>
#include <iostream>
// See Nineteen.md. The current graph stores both forced edges (g)
// and forced nonedges (f). Unseen entries remain free.
#ifdef NDEBUG
#error Run this verifier with assertions enabled
#endif
#include <cassert>
using namespace std;
using M=unsigned int;
M B(int x){return 1u<<x;}
int wt(M x){return __builtin_popcount(x);}
#define FOR(i,m) for(M left##i=(m),i;left##i&&((i=__builtin_ctz(left##i)),true);left##i&=left##i-1)
using Link=array<M,8>;
struct Edge{array<M,19> g{},f{};};
vector<Link> roots,links,local[4];
template<class G>bool edge(const G &g,M S){
 FOR(i,S)if(g[i]&S)return true;
 return false;
}
int count_edges(const Link&L){int c=0;for(M x:L)c+=wt(x);return c/2;}
// Assign edges to later labels one row at a time. A triangle is
// detected at its last vertex, using its two earlier neighbours.
void generate(Link L,int i=0){
 if(i==8){
  for(int j=0;j<8;j++){
   M s=255&~(L[j]|(B(j+1)-1));
   FOR(q,s){
    M t=s&~(L[q]|(B(q+1)-1));
    FOR(r,t)if(t&~(L[r]|B(r)))return;
   }
  }
  links.push_back(L);
  int d=wt(L[0]);if(L[0]==B(d+1)-2)local[d].push_back(L);
  return;
 }
 M t=255&~(B(i+1)-1);
 for(M s=t;;s=(s-1)&t){
  if(wt(s|L[i])>=2&&wt(s|L[i])<=3&&!edge(L,s|L[i])){
   Link w=L;w[i]|=s;bool good=true;
   FOR(j,s){w[j]|=B(i);if(wt(w[j])>3)good=false;}
   if(good)generate(w,i+1);
  }
  if(!s)break;
 }
}
vector<Link> mini[4][6];
// First take representatives under permutations of the r previously
// unused exterior labels. Then reduce the root link under all labels.
void canon(){
 for(int d=2;d<=3;d++)for(int r=0;r<=7-d;r++){
  for(auto L:local[d]){
   bool best=true;
   array<int,8> p{0,1,2,3,4,5,6,7};
   while(next_permutation(p.begin()+8-r,p.end())){
    Link h{};
    for(int i=0;i<8;i++)FOR(j,L[i])h[p[i]]|=B(p[j]);
    if(h<L){best=false;break;}
   }
   if(best)mini[d][r].push_back(L);
  }
 }

 set<Link> seen;
 for(auto L:links)if(!seen.count(L)){
  roots.push_back(L);
  array<int,8> p{0,1,2,3,4,5,6,7};
  do{
   Link h{};
   for(int i=0;i<8;i++)FOR(j,L[i])h[p[i]]|=B(p[j]);
   seen.insert(h);
  }while(next_permutation(p.begin(),p.end()));
 }
}
constexpr M O=(1u<<18)-256,FULL=(1u<<19)-1;
Link root;
int order[8],floor_edges;
unsigned long long states[9],subs[9];
vector<M> sub[1024][6];
void force(Edge &a,int x,M n,M f){
 a.g[x]|=n;a.f[x]|=f;
 FOR(j,n)a.g[j]|=B(x);
 FOR(j,f)a.f[j]|=B(x);
}
// Check necessary conditions on partial rows. Every edge has two
// or three common neighbours, with none adjacent to one another.
bool consistent(const Edge&a,M todo){
 FOR(i,todo){
  M q=a.g[i];if(wt(q)>8||wt(a.f[i])>10)return false;
  FOR(j,q){
   M common=q&a.g[j];
   if(wt(common)>3||edge(a.g,common))return false;
   if(wt(FULL&~(a.f[i]|a.f[j]|B(i)|B(j)))<2)return false;
  }
  FOR(j,q){
   M r=q&a.f[j];
   FOR(t,r) if(edge(a.f,r&a.f[t]))return false;
  }
 }
 return true;
}
long long finished;
// Complete all remaining rows inside the ten exterior vertices.
void finish(const Edge &a,int i){
 if(i==18){++finished;return;}
 M free=O&~(a.g[i]|a.f[i]|B(i));
 int need=8-wt(a.g[i]);
 if(need<0||need>wt(free))return;
 for(M s=free;;s=(s-1)&free){
  if(wt(s)==need){
   Edge w=a;
   force(w,i,s,free^s);
   if(consistent(w,FULL))finish(w,i+1);
  }
  if(!s)break;
 }
}
// At i we prescribe its whole neighbourhood and the induced link.
// Exterior labels 8,...,7+used have been encountered before.
void dfs(Edge a,int level,int used){
 ++states[level];if(level==8){finish(a,8);return;}
 int i=order[level];
 int t=wt(root[i]);
 M req=a.g[i]&O;
 int need=7-t-wt(req);if(need<0)return;
 M free=((B(used)-1)<<8)&~(a.g[i]|a.f[i]);
 for(int p=max(0,need+used-10);p<=min(need,wt(free));p++)for(M m:sub[free>>8][p]){
  int nu=used+need-p;
  M selected=req|(m<<8)|((B(nu)-B(used))<<8);
  // Labels in the candidate link correspond to the original root,
  // its common neighbours with i, then the selected exterior vertices.
  int x[8]={18},idx=1;
  FOR(j,root[i])x[idx++]=j;
  FOR(j,selected)x[idx++]=j;
  ++subs[level];
  Edge b=a;
  force(b,i,selected,O^selected);
  M map[32]={};
  for(int r=0;r<7-t;r++)for(M z=0;z<B(r);z++)map[z|B(r)]=map[z]|B(x[t+1+r]);
  for(const auto&ll:mini[t][nu-used]){
   if(count_edges(ll)<floor_edges)continue;
   bool ok=true;
   for(int r=1;r<8;r++){
    M near=map[ll[r]>>(t+1)];
    if((b.f[x[r]]&near)||(b.g[x[r]]&selected&~near)){ok=false;break;}
   }
   if(!ok)continue;
   Edge c=b;
   for(int r=1;r<=t;r++){
    M near=map[ll[r]>>(t+1)];
    force(c,x[r],near,selected^near);
   }
   FOR(j,selected){
    int r=t+1+wt(selected&(B(j)-1));
    M near=map[ll[r]>>(t+1)];
    c.g[j]|=near;c.f[j]|=selected&~(near|B(j));
   }
   if(consistent(c,root[i]|selected|B(i)))dfs(c,level+1,nu);
  }
 }
}
void solve(Link L){
 root=L;floor_edges=count_edges(L);
 M done=0;
 for(int i=0;i<8;i++){
  int best=-100;
  for(int j=0;j<8;j++)if(!(done&B(j))){
   int score=10*wt(L[j]&done)-wt(L[j]);
   if(score>best){order[i]=j;best=score;}
  }
  done|=B(order[i]);
 }
 Edge a;
 for(int i=0;i<8;i++){a.g[i]=L[i]|B(18);a.f[i]=255&~(L[i]|B(i));}
 a.g[18]=255;a.f[18]=O;
 FOR(i,O)a.f[i]=B(18);
 fill(states,states+9,0);fill(subs,subs+9,0);
 cout<<"root";for(M q:L)cout<<" "<<q;cout<<" t="<<floor_edges<<endl;
 finished=0;
 dfs(a,0,0);
 cout<<"completions "<<finished<<endl;
 assert(finished==0);
 for(int i=0;i<=8;i++)cout<<i<<" states "<<states[i]<<" choices "<<subs[i]<<endl;

}
int main(){
 for(M s=0;s<1024;s++)for(M t=s;;t=(t-1)&s){
  if(wt(t)<=5)sub[s][wt(t)].push_back(t);
  if(!t)break;
 }
 generate({});canon();
 cout<<links.size()<<" links "<<roots.size()<<" roots "<<local[2].size()<<" "<<local[3].size()<<endl;
 assert(links.size()==17640 && roots.size()==3);
 assert(local[2].size()==240 && local[3].size()==360);
 for(auto &L:roots)solve(L);
}
