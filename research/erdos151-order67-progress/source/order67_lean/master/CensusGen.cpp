// CensusGen.cpp -- emits the Lean certificate consumed by
// order67_lean/master/CensusCheck.lean.
//
// Build (MSVC):  cl /O2 /EHsc /std:c++17 /FI msvc_compat.h /Fe:caps_emit.exe CensusGen.cpp
// Run:           caps_emit.exe      (writes Level02Data.lean .. Level13Data.lean)
//
// The enumeration is the cap-seven saturated census of
// order67_unified_interval/pure_neighbourhoods/five/Caps.cpp, instrumented to
// emit, for every parent class and every admissible neighbourhood mask S, the
// complete carve tree.  Token encoding (preorder, 20 bits per token):
//   0                        the branch is legitimately skipped
//   1 + 16*(i*16+j)          saturation failure at the non-edge (i,j)
//   2 + 16*m                 cap failure witnessed by the triangle-free 8-set m
//   3 + 16*r, p0 p1 p2       leaf embedding into child r; p0..p2 hold the
//                            56-bit packed permutation, 20 bits each
//   4 + 16*(a*256+b*16+c)    branch on the triangle (a,b,c)
//// Emits a Lean-checkable certificate for the cap-7 saturated census, levels 2..13.
// Token encoding (preorder, one Nat per tree node):
//   0                       skip (branch not explored)
//   1 + 16*(i*16+j)         saturation failure witness, non-edge (i,j)
//   2 + 16*m                cap failure witness, triangle-free 8-set m
//   3 + 16*r , perm         good leaf: child index r, then packed permutation
//   4 + 16*(a*256+b*16+c)   branch node on triangle (a,b,c)
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <fstream>
#include <string>
#include <vector>
#include <unordered_map>
#include <utility>
#include <intrin.h>
static inline int popf(unsigned x){ return (int)__popcnt(x); }
static inline int ctzf(unsigned x){ unsigned long r; _BitScanForward(&r,x); return (int)r; }
using namespace std;
using M=unsigned int;
constexpr int MAXN=16;
using Graph=array<M,MAXN>;
int n, k;
int gmap[16];
M B(int i){return 1u<<i;}
int wt(M z){return popf(z);}
int ix(M z){return ctzf(z);}
#define EACH(x,m) for(M rem##x=(m),x;rem##x && ((x=ix(rem##x)),true);rem##x&=rem##x-1)
bool has_edge(const Graph &g, M s){
 EACH(i,s) if (g[i]&s) return true;
 return false;
}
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
M findTf(const Graph &g, M choices, int target, M chosen){
 if(target<=0) return chosen;
 while(wt(choices)>=target){
  int i=ix(choices); choices&=choices-1;
  M joint=g[i]&chosen;
  if(has_edge(g,joint)) continue;
  M rest=choices;
  EACH(j,joint) rest&=~(g[j]&g[i]);
  M r=findTf(g,rest,target-1,chosen|B(i));
  if(r) return r;
 }
 return 0;
}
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
  gmap[v]=i;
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
// ---- certificate emission (flat token stream) ----
static vector<unsigned long long> TOK;
static unsigned long long st_nodes=0, st_good=0, st_maxTok=0;

void emitSat(int i,int j){ TOK.push_back(1+16ULL*(i*16+j)); }
void emitCap(M m){ TOK.push_back(2+16ULL*(unsigned long long)m); }
void emitGood(int rep,const vector<int>&perm){
 TOK.push_back(3+16ULL*(unsigned long long)rep);
 unsigned long long p=0;
 for(size_t i=0;i<perm.size();++i) p += ((unsigned long long)perm[i]) << (4*i);
 TOK.push_back(p & 0xFFFFF);
 TOK.push_back((p>>20) & 0xFFFFF);
 TOK.push_back((p>>40) & 0xFFFFF);
}
void emitNode(int a,int b,int c){ TOK.push_back(4+16ULL*(unsigned long long)(a*256+b*16+c)); }

bool satFail(Graph& g,int&wi,int&wj){
 EACH(i,B(n+1)-1){
  M miss=(B(n+1)-1)&~(g[i]|(B(i+1)-1));
  EACH(j,miss) if(!has_edge(g,g[i]&g[j])){ wi=i; wj=j; return true; }
 }
 return false;
}
bool capFail(Graph& g, M& wit){ wit=findTf(g,B(n+1)-1,k+1,0); return wit!=0; }
bool findTri(const Graph&g, M S, int a[3]){
 int bestkey=-1;
 EACH(i,S){
  M st=S&g[i]&~(B(i+1)-1);
  EACH(j,st){
   M rest=st&g[j]&~(B(j+1)-1);
   if(!rest)continue;
   M l=ix(rest);
   int key=wt(g[i])+wt(g[j])+wt(g[l]);
   if(bestkey<0 || key<bestkey){ bestkey=key; a[0]=i;a[1]=j;a[2]=l; }
  }
 }
 return bestkey>=0;
}
void put(const Graph&g, int&rep, vector<int>&perm){
 Labels lab{};
 auto &vec=buckets[partition(g,lab)];
 for (int index:vec){
  const Graph&h=next_gen[index];
  Labels ll{}; partition(h,ll);
  Graph avail{};
  for(int i=0;i<=n;++i)for(int j=0;j<=n;++j) if(lab[i]==ll[j])avail[i]|=B(j);
  if(iso(g,h,avail,B(n+1)-1)){
   rep=index; perm.resize(n+1);
   for(int i=0;i<=n;++i) perm[i]=gmap[i];
   return;
  }
 }
 rep=(int)next_gen.size(); perm.resize(n+1);
 for(int i=0;i<=n;++i) perm[i]=i;
 vec.push_back(next_gen.size());next_gen.push_back(g);
}
void carve(Graph&g,M S,Graph&keep){
 ++st_nodes;
 int wi,wj; M cw;
 if(satFail(g,wi,wj)){ emitSat(wi,wj); return; }
 if(capFail(g,cw)){ emitCap(cw); return; }
 int a[3];
 if(findTri(g,S,a)){
  emitNode(a[0],a[1],a[2]);
  Graph old=keep;
  for(int f=0;f<3;++f){
   int u=a[f],w=a[(f+1)%3];
   if(keep[u]&B(w)){ TOK.push_back(0); }
   else if(wt(g[u])>wt(S)&&wt(g[w])>wt(S)){
    g[u]^=B(w);g[w]^=B(u);
    carve(g,S,keep);
    g[u]^=B(w);g[w]^=B(u);
   } else TOK.push_back(0);
   keep[u]|=B(w);keep[w]|=B(u);
  }
  keep=old; return;
 }
 ++st_good;
 int rep; vector<int> perm;
 put(g,rep,perm);
 emitGood(rep,perm);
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
   TOK.push_back(S);
   carve(g,S,keep);
  }
 }
}
// pack a graph into 224 bits (16 bits per row, 14 rows)
static unsigned long long packLow(const Graph&g,int ord){
 // returns the low 64 bits; the caller assembles 224 bits as 4 chunks
 unsigned long long v=0;
 for(int i=0;i<4 && i<ord;i++) v |= ((unsigned long long)(g[i]&0xFFFF)) << (16*i);
 return v;
}

static string hexNat(const vector<unsigned>& limbs){
 size_t hi=limbs.size();
 while(hi>0 && limbs[hi-1]==0) --hi;
 if(hi==0) return "0";
 string s="0x";
 for(size_t i=hi; i-- > 0; ){
  char buf[16];
  if(i==hi-1) sprintf(buf,"%x",limbs[i]);
  else sprintf(buf,"%08x",limbs[i]);
  s+=buf;
 }
 return s;
}

int main(){
 k=7;
 vector<Graph> curr(1);
 curr[0][0]=B(1);curr[0][1]=B(0);
 unsigned long long T_nodes=0,T_good=0,T_pairs=0,T_tok=0;
 for(n=2;n<=13;++n){
  bysize.assign(n+1,{});
  for(M s=0;s<B(n);++s)bysize[wt(s)].push_back(s);
  next_gen.clear();buckets.clear();
  st_nodes=st_good=0;
  vector<vector<unsigned long long>> certs(curr.size());
  for(size_t p=0;p<curr.size();++p){
   TOK.clear();
   extend(curr[p]);
   if(TOK.size()>st_maxTok) st_maxTok=TOK.size();
   certs[p]=TOK;
  }
  T_nodes+=st_nodes;T_good+=st_good;
  unsigned long long np=0,nt=0; for(auto&v:certs){ np+= (v.empty()?0:0); nt+=v.size(); }
  T_pairs+=np;T_tok+=nt;
  // write the Lean data file for this level
  char name[64]; sprintf(name,"Level%02dData.lean",n);
  FILE*f=fopen(name,"w");
  fprintf(f,"import order67_lean.master.CensusCheck\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 400000000\n\n");
  fprintf(f,"namespace Erdos151.Order67.Master.Region14\n\n");
  fprintf(f,"/-- Packed representatives of order %d (16 bits per row, 14 rows). -/\n",n+1);
  fprintf(f,"def childList%02d : List Nat := [\n",n);
  for(size_t c=0;c<next_gen.size();++c){
   std::vector<unsigned> limbs(7,0u);
   for(int i=0;i<=n;i++){
    unsigned v = next_gen[c][i] & 0xFFFF;
    unsigned pos = (unsigned)(16*i);
    unsigned li = pos/32, sh = pos%32;
    limbs[li] |= v << sh;
    if(sh+16 > 32 && li+1 < limbs.size()) limbs[li+1] |= v >> (32-sh);
   }
   fprintf(f,"  %s,\n",hexNat(limbs).c_str());
  }
  fprintf(f,"  ]\n\n");
  fprintf(f,"def certs%02d : List (Prod (List Nat) Nat) := [\n",n);
  for(size_t p=0;p<certs.size();++p){
   fprintf(f,"  ([\n");
   for(size_t st=0;st<certs[p].size();st+=64){
    std::vector<unsigned> limbs(40,0u);
    size_t cnt = certs[p].size()-st; if(cnt>64) cnt=64;
    for(size_t t=0;t<cnt;t++){
     unsigned long long v = certs[p][st+t] & 0xFFFFF;
     size_t pos = t*20; size_t li=pos/32; unsigned sh=(unsigned)(pos%32);
     limbs[li] |= (unsigned)(v << sh);
     if(sh+20>32) limbs[li+1] |= (unsigned)(v >> (32-sh));
    }
    fprintf(f,"   %s,\n",hexNat(limbs).c_str());
   }
   fprintf(f,"   ], %llu),\n",(unsigned long long)certs[p].size());
  }
  fprintf(f,"  ]\n\n");
  fprintf(f,"end Erdos151.Order67.Master.Region14\n");
  fclose(f);
  printf("n=%d parents=%d children=%d nodes=%llu good=%llu maxTokPerParent=%llu\n",
         n,(int)curr.size(),(int)next_gen.size(),st_nodes,st_good,st_maxTok);
  fflush(stdout);
  curr.swap(next_gen);
 }
 printf("TOTAL nodes=%llu good=%llu tokens=%llu maxTok=%llu\n",T_nodes,T_good,T_tok,st_maxTok);
 return 0;
}








