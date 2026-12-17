#define DENSE_FINAL
#include "denseExchange.cpp"
using Pattern=array<unsigned char,12>;
using Costs=array<array<int,13>,13>;
struct Profile{int x,y,z,t,p,h;long long basic=0,old=0,charge=0,owners=0,links=0;};
vector<Profile> rows;
using Local=array<int,9>;
map<Local,int> tab;
int domain(int i){
 Local z{};int n=0;
 bool isolated=false;
 for(int p=a[i];p;p&=p-1){
    int h=a[lo(p)]&a[i];
    if(!h)isolated=true;
    for(int q=h;q;q&=q-1)z[n]+=1<<(4*pc(a[lo(q)]&a[i]));
    n++;
 }
 sort(z.begin(),z.begin()+n);
 z[8]=n;int mask=tab[z];
 // With exactly two contacts every internal edge needs an internal common neighbour.
 if(isolated&&n>=6)mask&=~bit(n-6);
 return mask;
}
map<Pattern,Costs> cache;
const Costs& costs(Pattern key){
 auto [it,fresh]=cache.try_emplace(key);
 auto &dp=it->second;
 if(!fresh)return dp;
 for(auto &row:dp)row.fill(99);
 dp[0][0]=0;
 int n=0;
 for(int v:key){
   int d=(v%16)/2+3;
   for(int y=n;y>=0;y--)for(int z=n-y;z>=0;z--){
     int old=dp[y][z];dp[y][z]=99;
     if(old>=99)continue;
     for(int w=max(0,d-6);w<=2;w++){
       if(v>=16&&!((v/16-1)&bit(w)))continue;
       int &dest=dp[y+(w==1)][z+(w==2)];
       dest=min(dest,old+(v%2)*max(0,d-4-w));
     }
   }
   n++;
 }
 return dp;
}
int main(int argc,char **argv){
 assert(argc==3);
 ifstream table(argv[2]);int len;
 while(table>>len){
   Local z{};assert(len>=3&&len<=8);
   for(int i=0;i<len;i++)assert(table>>z[i]);
   z[8]=len;assert(table>>tab[z]);
 }
 assert(tab.size()==430);
 ifstream f("../order67_exclude45/residual11_exc.txt");ll code;string q;
 while(f>>q>>code)base.insert(signature(graph(code),11));
 assert(base.size()>100);
 ifstream g(argv[1]);Profile r{};
 while(g>>r.x>>r.y>>r.z>>r.t>>r.p>>r.h)rows.push_back(r);
 assert(rows.size()==336);
 map<Pattern,long long> hist;
 int e,order=0;
 while(cin>>e){
   assert(e==36);
   for(int i=0;i<12;i++)assert(cin>>a[i]);
   Pattern key{};
   for(int i=0;i<12;i++){
     int d=pc(a[i]);assert(d>=3&&d<=8);order=max(order,d);
     key[i]=16*(1+domain(i))+2*(d-3)+!base.count(signature(a,i));
   }
   sort(key.begin(),key.end());hist[key]++;
 }
 for(auto &[key,count]:hist){
   Pattern raw=key;
   for(auto &u:raw)u%=16;
   sort(raw.begin(),raw.end());
   auto &dp=costs(raw);
   auto &marked=costs(key);
   int n7=std::count(raw.begin(),raw.end(),9);
   for(auto &r:rows){
     if((order==8&&r.t<20)||dp[r.y][r.z]>=99)continue;
     r.basic+=count;
     if(max(n7,2*n7-r.z)>4*r.p)continue;
     r.old+=count;
     if(dp[r.y][r.z]>4*r.p)continue;
     r.charge+=count;
     if(r.h<0||dp[r.y][r.z]>r.p+3*r.h)continue;
     r.owners+=count;
     if(marked[r.y][r.z]<=r.p+3*r.h)r.links+=count;
   }
 }
 int idx=0;
 for(auto &r:rows)cout<<order<<","<<++idx<<","<<r.basic<<","<<r.old<<","<<r.charge<<","<<r.owners<<","<<r.links<<"\n";
}
