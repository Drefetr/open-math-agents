#include "peel.hpp"
// Only rejection by unequal invariants is used. Keep one four-bit
// counter per neighbour degree modulo eight, making the coarsening
// explicit even on exception inputs of maximum degree eight or nine.
// At most ten neighbours contribute, so no bucket can carry.
using Sig=array<uint32_t,11>;
set<Sig> base;
Sig signature(G a,int x){
 Sig r{};int n=0;
 for(int i=0;i<12;i++)if(i!=x){
   for(int p=a[i]&~bit(x);p;p&=p-1)
     r[n]+=uint32_t(1)<<(4*(pc(a[lo(p)]&~bit(x))%8));
   n++;
 }
 sort(r.begin(),r.end());return r;
}
G a;
int need1,need2;
vector<int> options[12];
bool passes(int i,int m){
 G b=a;b[i]=m^bit(i);
 for(int j=0;j<12;j++)if(j!=i)b[j]=(a[j]&~bit(i))|((b[i]>>j&1)<<i);
 Screen s{};s.budget=3000;
#ifdef ROOT_STAGE
 if(!roots[m][i])return true;
 s.budget=100000;
#endif
 return !s.run(b.data());
}
bool cover(int x,int y,int cap){
 if(!x)return true;
 if(pc(x)+pc(y)>cap*4)return false;
 int i=lo(x);
 for(int m:options[i]){
   int d=m>>12;m&=4095;if(d>cap)continue;
   if(cover((x&~m)|y,y&~m,cap-d))return true;
 }
 return false;
}
bool test(int cap){
 need1=need2=0;
 for(int i=0;i<12;i++){
   options[i].clear();
   if(pc(a[i])<7||base.count(signature(a,i)))continue;
   need1|=bit(i);
   if(pc(a[i])==8)need2|=bit(i);
 }
 if(!need1)return true;
 if(pc(need1)+pc(need2)>4*cap)return false;
 for(int m=0;m<4096;m++){
   if(!(m&need1)||pc(m)<4||pc(m)>3+cap||!tf(a,m))continue;
   bool bad=false;
   for(int p=m&need2;p;p&=p-1){
     int i=lo(p);
     if(peel(a,m^bit(i))||!passes(i,m)){bad=true;break;}
   }
   if(bad)continue;
   int good=m&need2;
   for(int p=m&need1&~need2;p;p&=p-1){
     int i=lo(p);
     if(!peel(a,m^bit(i))&&passes(i,m))good|=bit(i);
   }
   // A row can cover only those centre obligations it passes.
   for(int p=good;p;p&=p-1)options[lo(p)].push_back(good|((pc(m)-3)<<12));
 }
 return cover(need1,need2,cap);
}
#ifndef DENSE_FINAL
int main(){
 ifstream f("../order67_exclude45/residual11_exc.txt");ll t;string q;
 while(f>>q>>t)base.insert(signature(graph(t),11));
 assert(base.size()>100);
 int e,cap;
 while(cin>>e>>cap){
   for(int i=0;i<12;i++)assert(cin>>a[i]);
   if(test(cap)){cout<<e<<" "<<cap;for(int i=0;i<12;i++)cout<<" "<<a[i];cout<<"\n";}
 }
}
#endif
