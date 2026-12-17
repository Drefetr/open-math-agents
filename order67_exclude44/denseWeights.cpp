#include "peel.hpp"
using Sig=array<int,8>;
map<Sig,int> tab;
G a,allow,w; int e,cap;
vector<array<int,6>> domain[49];
int group[3];long long stats[49][5];
int wt(int h){int s=0;for(;h;h&=h-1)s+=w[lo(h)];return s;}
#ifdef FAMILY38
#include "profiles38.hpp"
#endif
#ifdef TRIPLE36
int forced;
bool complete36(int j,int k){
 int tens=0,slots=0,light=0;
 for(int i=0;i<12;i++){
    int c=8+w[i]-pc(a[i]);
    if(!w[i])light|=bit(i);
    int slack=(w[i]==2?lim:12-(w[i]!=0))-wt(a[i]);
    if(slack<0)return false;
    if(w[i]==2){
      if(pc(a[i])==7)tens++;
      int Y=4095^(a[i]|bit(i)),total=0;
      for(int q=Y;q;q&=q-1){
        int y=lo(q),r=a[y]&Y,h=8+w[y]-pc(a[y]);
        if(pc(a[y]&a[i])>5+w[y]||pc(r)+h<3)return false;
        if(pc(r)+h==3){
           int z=0;for(int p=r;p;p&=p-1)z+=pc(r&a[lo(p)]);
           if(z>2)return false;
        }
        total+=h;
      }
      if(total<pc(a[i]))return false;
    }
    slots+=min(slack,min(j+k,c)+min(k,c));
 }
 if(!tens||slots<3*lim)return false;
 for(int p=light;p;p&=p-1)for(int q=light&a[lo(p)];q;q&=q-1)
    if(pc(light&a[lo(p)]&a[lo(q)])>1)return false;
 return true;
}
#endif
bool rec(int i,int j,int k){
 if(!i){
   if(group[0]||group[1]||group[2])return false;
#ifdef TRIPLE36
   if(!complete36(j,k))return false;
#endif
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
#ifdef FAMILY38
   if(ok)ok=partial38(i);
#endif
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
#ifdef TRIPLE36
    if((forced&bit(i))&&!(allow[i]&=4))return false;
#endif
#ifdef NINEONLY
    if(n==7&&!(allow[i]&=2))return false;
#endif
    w[i]=lo(allow[i]);
#ifdef FAMILY38
    largestT[i]=tops[z];
    if(w[i]==1&&n==7)
      for(int p=a[i];p;p&=p-1)if(!(a[i]&a[lo(p)])){allow[i]&=~2;break;}
    if(!allow[i])return false;
    w[i]=lo(allow[i]);
#endif
 }
 s[1]++;
 for(int i=0;i<12;i++)if(wt(a[i])>12-(w[i]!=0))return false;
 s[2]++;
 for(auto [c,x,y,z,j,k]:domain[e]){
#ifdef FAMILY38
    setLimit38(j+2*k,c);
    int d=0,u=0;
    for(int i=0;i<12;i++){
       d+=w[i]==2;u+=w[i];
       if(w[i]==2&&wt(a[i])>lim){d=13;break;}
    }
    if(d>z||u>y+2*z)continue;
#endif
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
#ifdef FAMILY38
 read38((string(table)+".top").c_str());
#else
 ifstream g("peelDomain.csv");string l;getline(g,l);
 while(getline(g,l)){
   replace(l.begin(),l.end(),',',' ');stringstream r(l);int D,b,c,h,B,j,k,s,t,m;
   assert(r>>D>>b>>c>>h>>B>>j>>k>>s>>t>>m);
   if(D==10)domain[m].push_back({40+s-2*t,b-10+j+k,c-j,h-1-k,j,k});
 }
#endif
 for(auto &v:domain)sort(v.rbegin(),v.rend());
}
#ifndef DENSE_FINAL
int main(int argc,char **argv){assert(argc==2);load(argv[1]);
#ifdef TRIPLE36
 e=36;while(cin>>forced){
#else
 while(cin>>e){
#endif
   for(int i=0;i<12;i++)assert(cin>>a[i]);
   if(e<=42&&check()){cout<<e<<" "<<cap;
#ifdef TRIPLE36
   cout<<" "<<forced;
#endif
   for(int i=0;i<12;i++)cout<<" "<<a[i];cout<<"\n";}
 }
 for(int i=0;i<=42;i++)if(stats[i][0])cerr<<i<<" "<<stats[i][0]<<" "<<stats[i][1]<<" "<<stats[i][2]<<" "<<stats[i][3]<<"\n";
}
#endif
