#include "peel.hpp"
void replace_at(G& a,int i,int m){
 a[i]=m;
 for(int j=0;j<12;j++)a[j]=(a[j]&~bit(i))|((m>>j&1)<<i);
}
using Sig=array<ll,11>;
Sig sig(const G &a){
 Sig z{};
 for(int i=0;i<11;i++)
  for(int p=a[i]&(L-1);p;p&=p-1)
    z[i]+=1ULL<<(4*pc(a[lo(p)]&(L-1)));
 sort(z.begin(),z.end());
 return z;
}
set<Sig> base,first;
bool viable(const G &a,const G &w){
 for(int i=0;i<12;i++){
    int sum=0;
    for(int p=a[i];p;p&=p-1)sum+=w[lo(p)];
    if(w[i]>2 || sum>12-(w[i]!=0)) return false;
 }
 return true;
}
long long tried,hard,extensions;
bool valid(G a,int i,int m,int old){
 replace_at(a,i,m);
 if(pc(a[11])<=1)return old==2;
 if(peel(a,a[11]))return old!=0;
 if(old!=0)return true;
 tried++;
 Screen s{};s.budget=30000;
 if(s.run(a.data()))return false;
 hard++;return true;
}
void run(ll t,G w0){
 G a=graph(t);
 vector<pair<int,int>> rows[11];
 for(int m=1;m<L;m++)if(pc(m)<=7&&tf(a,m))
 for(int u=m;u;u&=u-1){
   int i=lo(u);if(pc(a[i])<4)continue;
   G b=a;replace_at(b,i,m^bit(i));auto z=sig(b);
   int old=first.count(z)?2:base.count(z);
   if(old||pc(m)<7)rows[i].push_back({m,old});
 }
 for(int ext=0;ext<L;ext++){
    replace_at(a,11,ext);
    if(pc(ext)<2||pc(ext)>8||!peel(a,ext))continue;
    extensions++;
    G w=w0;
    for(int j=0;j<12;j++)w[j]=max(w[j],pc(a[j])-6);
    vector<int> opts[11];bool built[11]={};
    bool change=true;
    while(change&&viable(a,w)){
      change=false;
      for(int i=0;i<11;i++){
       int d=pc(a[i]),c=8+w[i]-d;
       if(c>=4)continue;
       if(!built[i]){
         built[i]=true;
         for(auto [m,old]:rows[i])for(int M:{m,m|L}){
           if(pc(M)>7||pc(M)<3||!tf(a,M))continue;
           if(!old&&!(M&L))continue;
           if(valid(a,i,M^bit(i),old))opts[i].push_back(M^bit(i));
         }
       }
       vector<int> choices;
       bool star=false;
       for(int M:opts[i]){
          int sum=w[i];for(int p=M;p;p&=p-1)sum+=w[lo(p)];
          if(sum>10)continue;
          choices.push_back(M);
          bool ok=true;for(int p=M&a[i];p;p&=p-1)if(!(a[lo(p)]&a[i]))ok=false;
          star|=ok;
       }
       if(c==2 && !joint(a,i,choices,true))w[i]++,change=true;
       if(8+w[i]-d==3 && !star && !joint(a,i,choices,false))w[i]++,change=true;
       if(!viable(a,w))break;
      }
    }
    if(viable(a,w)){
        cout<<t<<" "<<ext;
        for(int u=0;u<12;u++)cout<<" "<<w[u];
        cout<<"\n";
    }
 }
}
int main(int argc,char **argv){
 assert(argc==3);
 string s;ll t;int h;
 ifstream f(argv[1]),g(argv[2]);
 while(f>>s>>t)base.insert(sig(graph(t)));
 while(g>>t){first.insert(sig(graph(t)));for(int i=0;i<11;i++)assert(g>>h);}
 assert(base.size()>100 && first.size()>10);
 while(cin>>t){
   G w{};for(int i=0;i<11;i++)assert(cin>>w[i]);
   run(t,w);
 }
 cerr<<extensions<<" "<<tried<<" "<<hard<<endl;
 return 0;
}
