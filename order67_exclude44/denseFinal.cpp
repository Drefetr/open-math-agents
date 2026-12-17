#define DENSE_FINAL
#include "denseExchange.cpp"
namespace Weights {
#include "denseWeights.cpp"
}
using Weights::w;
int capBound,count9,count10;
#include "jointDense.hpp"
G req;
bool checkWeights(int i,int j,int k){
 using Weights::group;
 if(i){
   i--;
   for(int x=0;x<3;x++)if((Weights::allow[i]&bit(x))&&group[x]){
     w[i]=x;group[x]--;bool ok=true;
     for(int h=a[i];h;h&=h-1)if(Weights::wt(a[lo(h)])>12-(w[lo(h)]!=0))ok=false;
     if(ok&&checkWeights(i,j,k))return true;
     group[x]++;w[i]=lo(Weights::allow[i]);
   }
   return false;
 }
 int slots=0,one=0,two=0,zero=0;
 for(int v=0;v<12;v++){
   int c=8+w[v]-pc(a[v]),b=12-(w[v]!=0)-Weights::wt(a[v]);
   if(b<0)return false;
   slots+=min(b,min(c,j+k)+min(c,k));
   if(req[v]&&c<=3){
     one|=bit(v);
     if(c==2)two|=bit(v);
   }
   if(!w[v])zero|=bit(v);
   if(c==2)for(int p=a[v];p;p&=p-1)if(!(a[lo(p)]&a[v]))return false;
 }
 if(slots<3*(j+2*k)||pc(one)+pc(two)>4*capBound)return false;
 for(int p=zero;p;p&=p-1)for(int q=a[lo(p)]&zero;q;q&=q-1){
    int h=a[lo(p)]&a[lo(q)];
    if(pc(h)>3||pc(h&zero)>1)return false;
 }
 count9=j;count10=k;
 return cover(one,two,capBound) && jointRows(one,two,capBound);
}
bool finish(int e,int cap){
 for(int i=0;i<12;i++){
    req[i]=!base.count(signature(a,i));options[i].clear();candidates[i].clear();
 }
 for(int m=0;m<4096;m++){
    int cost=pc(m)-3;
    if(cost<1||cost>cap||pc(m)>7||!tf(a,m))continue;
    int good=0;
    for(int p=m;p;p&=p-1){
      int i=lo(p);
      if(pc(a[i])>=5&&(!req[i]||!peel(a,m^bit(i)))&&passes(i,m))good|=bit(i);
    }
    eligible[m]=good;for(int p=good;p;p&=p-1)candidates[lo(p)].push_back(m);
    for(int p=good;p;p&=p-1)options[lo(p)].push_back(good|(cost<<12));
 }
 Weights::a=a;Weights::e=e;
 bool ok=Weights::check();assert(ok);
 for(int i=0;i<12;i++)w[i]=lo(Weights::allow[i]);
 for(auto [c,x,y,z,j,k]:Weights::domain[e]){
   if(c>cap)continue;
   capBound=c;
   Weights::group[0]=x;Weights::group[1]=y;Weights::group[2]=z;
   if(checkWeights(12,j,k))return true;
 }
 return false;
}
#ifndef ROOT_STAGE
int main(int argc,char **argv){
 assert(argc==2);
 ifstream f("../order67_exclude45/residual11_exc.txt");ll t;string q;
 while(f>>q>>t)base.insert(signature(graph(t),11));
 assert(base.size()>100);
 Weights::load(argv[1]);
 int e,cap;
 while(cin>>e>>cap){
   for(int i=0;i<12;i++)assert(cin>>a[i]);
   if(finish(e,cap)){cout<<e<<" "<<cap;for(int i=0;i<12;i++)cout<<" "<<a[i];cout<<endl;}
 }
}
#endif
