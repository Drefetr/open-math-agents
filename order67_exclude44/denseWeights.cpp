#include "peel.hpp"
using Sig=array<int,8>;
map<Sig,int> tab;
G a,allow,w; int e,cap;
vector<array<int,6>> domain[49];
int group[3];long long stats[49][5];
int wt(int h){int s=0;for(;h;h&=h-1)s+=w[lo(h)];return s;}
bool rec(int i,int j,int k){
 if(!i){
   if(group[0]||group[1]||group[2])return false;
   for(int v=0;v<12;v++){
     int c=8+w[v]-pc(a[v]),extra=max(0,c-(10-j-k));
     if(wt(a[v])+extra+max(0,extra-j)>12-(w[v]!=0))return false;
   }
   return true;
 }
 i--;
 for(int x=0;x<3;x++)if((allow[i]&bit(x))&&group[x]){
   w[i]=x;group[x]--;bool ok=true;
   for(int h=a[i];h;h&=h-1)if(wt(a[lo(h)])>12-(w[lo(h)]!=0))ok=false;
   if(ok&&rec(i,j,k))return true;
   group[x]++;w[i]=lo(allow[i]);
 }
 return false;
}
bool check(){
 auto &s=stats[e];s[0]++;
 for(int i=0;i<12;i++){
    Sig z{};int n=0;
    for(int p=a[i];p;p&=p-1){
      for(int q=a[i]&a[lo(p)];q;q&=q-1)z[n]+=1<<(4*pc(a[lo(q)]&a[i]));
      n++;
    }
    sort(z.begin(),z.begin()+n);
    if(!(allow[i]=tab[z]))return false;
    w[i]=lo(allow[i]);
 }
 s[1]++;
 for(int i=0;i<12;i++)if(wt(a[i])>12-(w[i]!=0))return false;
 s[2]++;
 for(auto [c,x,y,z,j,k]:domain[e]){
    group[0]=x;group[1]=y;group[2]=z;
    if(rec(12,j,k)){s[3]++;cap=c;return true;}
 }
 return false;
}
void load(const char* table){
 ifstream f(table);int n;
 while(f>>n){
  Sig z{};for(int i=0;i<n;i++)assert(f>>z[i]);assert(f>>tab[z]);
 }
 assert(tab.size()>100);
 ifstream g("peelDomain.csv");string l;getline(g,l);
 while(getline(g,l)){
   replace(l.begin(),l.end(),',',' ');stringstream r(l);int D,b,c,h,B,j,k,s,t,m;
   assert(r>>D>>b>>c>>h>>B>>j>>k>>s>>t>>m);
   if(D==10)domain[m].push_back({40+s-2*t,b-10+j+k,c-j,h-1-k,j,k});
 }
 for(auto &v:domain)sort(v.rbegin(),v.rend());
}
#ifndef DENSE_FINAL
int main(int argc,char **argv){assert(argc==2);load(argv[1]);
 while(cin>>e){
   for(int i=0;i<12;i++)assert(cin>>a[i]);
   if(e<=42&&check()){cout<<e<<" "<<cap;for(int i=0;i<12;i++)cout<<" "<<a[i];cout<<"\n";}
 }
 for(int i=0;i<=42;i++)if(stats[i][0])cerr<<i<<" "<<stats[i][0]<<" "<<stats[i][1]<<" "<<stats[i][2]<<" "<<stats[i][3]<<"\n";
}
#endif
