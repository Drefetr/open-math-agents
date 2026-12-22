// Generate LateCap.lean from the residuals in the original Caps.cpp.
// From the root of the project:
//   sed '/^void solve18(const Graph\&g){/a\ for(int i=0;i<14;i++)cerr<<g[i]<<" ";cerr<<endl;' order67_unified_interval/pure_neighbourhoods/five/Caps.cpp >/tmp/caps.cpp
//   g++ -std=c++17 -O3 /tmp/caps.cpp -o /tmp/caps && /tmp/caps 2>/tmp/graphs
//   g++ -std=c++17 -O3 order67_lean/master/LateCap.cpp -o /tmp/latecap
//   /tmp/latecap </tmp/graphs >order67_lean/master/LateCap.lean
//
// Duplicate visits with literally equal matrices are stored just once.
// Of every trial missing one specified position, a tf7 challenge
// forces one of the children. Pick a challenge that minimizes the
// number of surviving trials. Called independently of certificate
// checking; only the Lean terms it writes are used in the proof.
#include <bits/stdc++.h>
using namespace std;
using M=int;
M g[14];
#define wt __builtin_popcount
#define B(i) (1<<(i))
#define EACH(i,m) for(int z##i=(m),i=0;z##i&&(i=__builtin_ctz(z##i),1);z##i&=z##i-1)
bool has_edge(M m){EACH(i,m)if(g[i]&m)return true;return false;}
bool tri(M m){EACH(i,m)if(has_edge(g[i]&m))return true;return false;}
const int all=B(14)-1;
M eligible,few;
vector<M> tf7, choices;
bool legal[1<<14];
string sf(int i){return to_string(i);}
string tree(M I,M excluded,M a,int d=8){
 assert(d);
 if(tri(a)){
  EACH(i,a)EACH(j,g[i]&a)EACH(k,g[j]&g[i]&a)
    return ".tri "+sf(i)+" "+sf(j)+" "+sf(k);
 }
 if(wt(a)>7)return ".large";
 vector<M> best;
 int score=INT_MAX,chosen=0;
 for(M q0:tf7){
   M q=q0&~excluded;
   if((a&q&I)||has_edge(q&a)) continue;
   vector<M> cand;
   int c=0;
   EACH(i,q){
    if(I&B(i)){
      cand.push_back(a|B(i)); if(legal[cand.back()])++c;
    }else EACH(j,g[i]&q&~I&(B(i)-1)){
      cand.push_back(a|B(i)|B(j));if(legal[cand.back()])++c;
    }
   }
   int t=c*100+(int)cand.size();
   if(t<score)score=t,best=cand,chosen=q0;
 }
 assert(score<INT_MAX);
 string s=".hit "+sf(chosen)+" [";
 for(auto b:best)s+=tree(I,excluded,b,d-1)+",";
 if(!best.empty())s.pop_back();
 return s+"]";
}
map<int,string> memo;
string plan(M I){
 if(!I)return ".empty";
 if(memo.count(I))return memo[I];
 M common=(I&~few)|(all&~eligible);
 for(M s:choices){
  M J=s&I; if(!J)continue;
  bool ok=true;
  for(M q:tf7)if(!(q&J)&&!has_edge(q&s)){ok=false;break;}
  if(ok)common&=s;
  if(!common)break;
 }
 if(common&~I)common&=~I;
 if(common){
   int u=__builtin_ctz(common);
   auto tr=tree(I,B(u),0);
   return memo[I]=".both "+sf(u)+" ("+tr+") ("+((I&B(u))?plan(I^B(u)):".empty")+")";
 }
 assert(has_edge(I));
 string result;
 EACH(i,I)EACH(j,g[i]&I&(B(i)-1)){
  string s=".split "+sf(i)+" "+sf(j)+" ("+plan(I^B(i))+") ("+plan(I^B(j))+")";
  if(result.empty()||s.size()<result.size())result=s;
 }
 return memo[I]=result;
}
int main(){
 int count=0;
 cout<<R"source(import order67_lean.master.LatePlan

/-! Extension certificates for the cap-seven cores from Caps.cpp.
The witness for each core is replayed in the kernel. -/
namespace Erdos151.Order67.Master.Region14

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

)source";
 set<array<M,14>> seen;
 while(cin>>g[0]){
  for(int i=1;i<14;i++)cin>>g[i];
  array<M,14> a;copy(g,g+14,a.begin());
  if(!seen.insert(a).second)continue;
  eligible=few=0;
  EACH(i,all){if(wt(g[i])<=6)eligible|=B(i);if(wt(g[i])<=5)few|=B(i);}
  choices.clear();tf7.clear();memo.clear();
  for(M s=1;s<=all;++s)if((legal[s]=wt(s)<=7&&!tri(s))){
   choices.push_back(s);if(wt(s)==7)tf7.push_back(s);
  }
  string cert=plan(eligible);
  cout<<"def graph"<<count<<" : Rows := [";
  for(int i=0;i<14;i++)cout<<(i?",":"")<<g[i];
  cout<<"]\ntheorem graph"<<count<<"_excluded : excluded graph"<<count<<" :=\n"
      <<"  checked graph"<<count<<" ("<<cert<<") (by decide +kernel)\n"<<endl;
  ++count;
 }
 assert(count==214);
 cout<<"end Erdos151.Order67.Master.Region14"<<endl;
}
