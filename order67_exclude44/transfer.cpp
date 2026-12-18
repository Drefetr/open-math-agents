#define DENSE_FINAL
#include "denseExchange.cpp"
#ifdef FASTHEADS
#include "fastHeads.hpp"
#endif
namespace W {
#include "denseWeights.cpp"
}
using Key=array<int,11>;
map<Key,int> tables[2];
int budget=1500;
int owner[4096],cacheTag[12][4096],cacheValue[12][4096],serial;
int directState[12][4096];
G req,allow;
using W::w;
vector<int> rows[12];
int full=4095;
Key key(const G& g,int mask,int point){
 Key z{};int n=2;z[0]=pc(mask);
 for(int p=mask;p;p&=p-1){
    int i=lo(p),v=0;
    for(int q=g[i]&mask;q;q&=q-1)v+=1<<(4*pc(g[lo(q)]&mask));
    z[n++]=v;if(i==point)z[1]=v;
 }
 sort(z.begin()+2,z.begin()+n);return z;
}
int lookup(int tag,Key z){
 auto it=tables[tag].find(z);return it==tables[tag].end()?0:it->second;
}
int root(int i,int m){
 int h=m&a[i];
 if(cacheTag[i][h]!=serial){
    cacheTag[i][h]=serial;G b=a;
    b[i]=h;
    for(int p=a[i]^h;p;p&=p-1)b[lo(p)]^=bit(i);
    cacheValue[i][h]=lookup(0,key(b,a[i]|bit(i),i));
 }
 return cacheValue[i][h];
}
bool testDirect(int i,int m){
 int &r=directState[i][m];
 if(!r){
   G g=a;g[i]=m^bit(i);
   for(int j=0;j<12;j++)if(j!=i)g[j]=(g[j]&~bit(i))|((g[i]>>j&1)<<i);
#ifdef FASTHEADS
   FastHeads s{};
#else
   Screen s{};
#endif
   s.budget=budget;r=s.run(g.data())?-1:1;
 }
 return r>0;
}
int heavy,charge,weightMask;
int sum(int h){int n=0;for(;h;h&=h-1)n+=w[lo(h)];return n;}
bool usable(int m){
 if(pc(m)-3>charge||!(owner[m]&weightMask))return false;
 for(int p=heavy;p;p&=p-1)if(!(m&~a[lo(p)]))return false;
 return sum(m)<=10;
}
bool supports(int i,int c){
 int h=a[i],need=0;
 if(c==2)for(int p=h;p;p&=p-1){
   int d=pc(a[lo(p)]&h);if(!d)return false;if(d==1)need|=p&-p;
 }
 vector<int> good;
 for(int m:rows[i]){
   if(!(root(i,m)&bit(w[i]))||!usable(m))continue;
   if(c==2&&!(h&m))continue;
   if(!testDirect(i,m))continue;
   if(c==3)return true;
   for(int n:good)if(pc(m)+pc(n)<=charge+6&&!(need&~(m|n))&&indep(a,m&n))return true;
   good.push_back(m);
 }
 return false;
}
bool sizes(int i,int n0,int n1,int n2){
 if(i==12)return n0==0&&n1==0&&n2==0;
 for(int k=w[i];k<3;k++)if(allow[i]&bit(k)){
   if((k==0?n0:k==1?n1:n2)==0)continue;
   int old=w[i];w[i]=k;
   bool ok=true;
   for(int p=a[i]|bit(i);p;p&=p-1)if(sum(a[lo(p)])>12-(w[lo(p)]!=0)){ok=false;break;}
   if(ok&&sizes(i+1,n0-(k==0),n1-(k==1),n2-(k==2))){w[i]=old;return true;}
   w[i]=old;
 }
 return false;
}
int run(int e,int cap){
 ++serial;W::a=a;W::e=e;bool yes=W::check();assert(yes&&cap==W::cap);
 heavy=0;charge=cap;weightMask=7;
 for(int i=0;i<12;i++){
   allow[i]=W::allow[i];w[i]=lo(allow[i]);
   if(w[i]==2)heavy|=bit(i);
   req[i]=!base.count(signature(a,i));rows[i].clear();
 }
 for(int p=heavy;p;p&=p-1){
   int i=lo(p);
   for(int q=full&~(a[i]|bit(i));q;q&=q-1){
      int j=lo(q),low=pc(a[i]&a[j])-5;
      if(low>2)return 0;
      w[j]=max(w[j],low);
   }
 }
#ifdef FAMILY38
 int required7=0;
 for(int i=0;i<12;i++)required7+=req[i]&&pc(a[i])==7;
 if(required7>4*cap)return 0;
#endif
 memset(directState,0,sizeof directState);
 for(int m=1;m<=full;m++){
   if(pc(m)<3||pc(m)>7||pc(m)>cap+3||!tf(a,m))continue;
   int mask=7;
   for(int p=m;p&&mask;p&=p-1)mask&=lookup(1,key(a,m,lo(p)));
   owner[m]=mask;
   if(!mask||!usable(m))continue;
   for(int p=m;p;p&=p-1){
      int i=lo(p);
      if(pc(a[i])<5||(req[i]&&peel(a,m^bit(i))))continue;
      rows[i].push_back(m);
   }
 }
 for(;;){
   bool changed=false;
   for(int i=11;i>=0;i--){
     while(w[i]<3){
       int c=8+w[i]-pc(a[i]);
       if((allow[i]&bit(w[i]))&&(c>3||supports(i,c)))break;
       w[i]++;changed=true;
     }
     if(w[i]>2||sum(a[i])>12-(w[i]!=0))return 1;
     if(w[i]==2)heavy|=bit(i);
   }
   int best=-1,ms=0;
   for(auto [q,n0,n1,n2,j,k]:W::domain[e]){
     if(q>charge||pc(heavy)>n2||sum(full)>n1+2*n2)continue;
#ifdef FAMILY38
     if(2*required7-n2>4*q)continue;
#endif
     if(!sizes(0,n0,n1,n2))continue;
     best=max(best,q);ms|=1|(j?2:0)|(k?4:0);
   }
   if(best<0)return 2;
   if(best!=charge||ms!=weightMask)changed=true;
   charge=best;weightMask=ms;
   if(!changed)return 3;
 }
}
void init(char **argv){
 W::load(argv[1]);
 ifstream f("../order67_exclude45/residual11_exc.txt");ll t;string q;
 while(f>>q>>t)base.insert(signature(graph(t),11));assert(base.size()>100);
 ifstream g(argv[2]);int tag,k,d,u,n;
 while(g>>tag>>k>>d>>u>>n){
   Key z{};z[0]=n;z[1]=u;assert(n<=9&&n==d+1-tag);
   for(int i=0;i<n;i++)assert(g>>z[2+i]);
   tables[tag][z]|=bit(k);
 }
 assert(tables[0].size()>100&&tables[1].size()>10);
}
#ifndef TRANSFER_LIB
int main(int argc,char**argv){
 assert(argc==4);init(argv);budget=atoi(argv[3]);int e,cap;long long stat[4]={};
 while(cin>>e>>cap){
   for(int i=0;i<12;i++)assert(cin>>a[i]);
   int v=run(e,cap);stat[v]++;
   if(v==3){
     cout<<e<<" "<<cap;for(int i=0;i<12;i++)cout<<" "<<a[i];cout<<"\n";
   }
 }
 for(auto x:stat)cerr<<x<<" ";cerr<<endl;
}
#endif
