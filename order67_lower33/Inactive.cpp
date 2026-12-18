// Inactive graphs and extensions at seven exterior neighbours. C++17.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <vector>
using namespace std;
using Graph = array<int,16>;
using Key = array<unsigned long long,16>;
int card(int s){return __builtin_popcount(s);}
int first(int s){return __builtin_ctz(s);}
bool independent(const Graph& g,int s){
    for(int a=s;a;a&=a-1)if(g[first(a)]&s)return false;
    return true;
}
bool no_triangle(const Graph& g,int s){
    for(int a=s;a;a&=a-1)if(!independent(g,g[first(a)]&s))return false;
    return true;
}
bool iso(const Graph& g,const Graph& f,int n){
    auto attempt=[&](auto& self,int i,int rem,array<int,16> m)->bool{
        if(i==n)return true;
        for(int q=rem;q;q&=q-1){
            int j=first(q);
            if(card(g[i])!=card(f[j]))continue;
            bool ok=true;
            for(int k=0;k<i;k++)if(((g[i]>>k)^(f[j]>>m[k]))&1)ok=false;
            if(!ok)continue;
            m[i]=j;
            if(self(self,i+1,rem^(1<<j),m))return true;
        }
        return false;
    };
    return attempt(attempt,0,(1<<n)-1,{});
}
vector<Graph> grow(const vector<Graph>& old,int n,bool links){
    map<Key,vector<Graph>> groups;
    vector<Graph> out;
    for(auto& f:old)for(int s=0;s<(1<<(n-1));s++){
        if(!(links?independent(f,s):no_triangle(f,s)))continue;
        Graph g=f;
        g[n-1]=s;
        for(int a=s;a;a&=a-1)g[first(a)]|=1<<(n-1);
        Key key{};
        for(int i=0;i<n;i++)for(int a=g[i];a;a&=a-1)
            key[i]+=1ull<<(4*card(g[first(a)]));
        sort(key.begin(),key.end());
        auto& group=groups[key];
        if(any_of(group.begin(),group.end(),[&](const Graph& p){return iso(g,p,n);}))continue;
        group.push_back(g);
        out.push_back(g);
    }
    return out;
}
bool colourable(const Graph& g,int n){
 auto f=[&](auto& self,int rest,array<int,4> pt,int used)->bool{
  if(!rest)return true;
  int best=first(rest),score=-1;
  for(int q=rest;q;q&=q-1){
   int j=first(q),s=card(g[j]);
   for(int a=0;a<used;a++)if(pt[a]&g[j])s+=16;
   if(s>score)score=s,best=j;
  }
  for(int k=0;k<4&&k<=used;k++)if(!(pt[k]&g[best])){
   auto p=pt;p[k]|=1<<best;
   if(self(self,rest^(1<<best),p,max(k+1,used)))return true;
  }
  return false;
 };
 return f(f,(1<<n)-1,{},0);
}
long long generated,saturated,obstructions; vector<Graph> obs;
// Minimum-degree root v is last. X=N(v), Y is the remaining r-set.
// Extend by choosing each Y-to-X neighbourhood, checking minimum degrees
// and excluding triangles in each newly inserted Y vertex's earlier link.
void test(const Graph& X,const Graph& Y,int d,int r){
 int n=d+1+r;
 Graph g{};
 for(int i=0;i<d;i++){
  if(card(X[i])+1+r<d)return;
  g[i]=X[i]|(1<<(d+r));g[d+r]|=1<<i;
 }
 vector<int> opts[16];
 for(int i=0;i<r;i++){
  g[i+d]=Y[i]<<d;
  for(int s=0;s<(1<<d);s++)if(!independent(X,s)&&card(s)+card(Y[i])>=d)opts[i].push_back(s);
 }
 auto rec=[&](auto& self,int i,Graph h)->void{
  for(int j=0;j<d;j++)if(card(h[j])+r-i<d)return;
  if(i==r){
   generated++;
   for(int u=0;u<n;u++)for(int v=0;v<u;v++)if(!(h[u]>>v&1)&&independent(h,h[u]&h[v]))return;
   saturated++;
   if(colourable(h,n))return;
   obstructions++;
   for(auto &p:obs)if(iso(h,p,n))return;
   obs.push_back(h);

   return;
  }
  for(int s:opts[i]){
   int nb=h[i+d]&((1<<(i+d))-1);
   if(!no_triangle(h,nb|s))continue;
   Graph q=h;
   for(int j=s;j;j&=j-1)q[first(j)]|=1<<(i+d);
   q[i+d]|=s;
   self(self,i+1,q);
  }
 };
 rec(rec,0,g);
}

const char *witness[]={
    "1122244211246244414422141121124",
    "1124214441121424224612412241214",
    "1124214441121424224612412412214",
    "1262141224441442211412411141422",
    "442111122144162244222144411112",
    "1146221424214222214241442411241",
    "112442244112124112244214442125",
    "11144411244444121641242212221124",
    "11122411144412442442242642224111",
    "11244211462214414211422114122444",
    "4412211426221442244124111141422",
    "114144221112222624422444112411",
    "112224421124624441442214112124",
    "112421441121424224612412241214",
    "111442224411612142244214424112",
    "112421444112142422461241241214",
    "112421444112142422461241221214",
    "112221444121444224612414212214",
    "224111114421162422441424422411",
    "144412324414224414211121422441",
    "126214122444144221412411141422",
    "126214122444144221141241114142",
    "22141111442242446214112241144",
    "22441112442212444214442312144",
    "126441242212444412441224211421",
    "1144414211211424241412242224421",
    "4114424211111422241112244224421",
    "1114411244444121641242212221124",
    "4114411421411421241212246224421",
    "4114411421411421241212246224421",
    "4114414211211422241412244224421",
    "4141144142241122142112264212444",
    "1164241422112222411112444244221",
    "1124421146221441421422114122444",
    "1126441144412424412421224211421",
    "1122421146221441441144211412224",
    "11222442112462444144221412124",
    "11242144112142422461241241214",
    "11242144112142422461241221214",
    "11144222441161142244214424112",
    "11124222441161414424421442212",
    "11242144411214242246124122114",
    "12222144621144412411424121124",
    "11222144412144422461241422214",
    "21164214224411144122414411422",
    "22141114422412242414112414142",
    "114441421211424241412242224421",
    "224112441211242421411424142244",
    "211244112111444421114222422441",
    "211212441211242421411424142244",
    "411441142411421241212246224421",
    "116441142411224241212442244221",
    "112642114421242241241224411421",
    "112242114622144144144211412224",
    "11221241211242421414424442241",
    "11444114241122412422244224111",
};
// Minimum total copies on seven new spokes when coverage of them is optional.
using Masks=array<Graph,16>;
int cost7(const Masks& mask,int s){
    assert(card(s)==7);
    int total=0;
    for(int bit=1;bit<=4;bit*=2){
        int best=8;
        for(int p=s;;p=(p-1)&s){
            if(card(p)<best){
                bool ok=true;
                for(int q=s;q&&ok;q&=q-1){
                    int i=first(q);
                    for(int r=q&(q-1);r;r&=r-1){
                        int j=first(r);
                        if(!mask[i][j])continue;
                        int z=bool(mask[i][j]&bit)+((p>>i)&1)+((p>>j)&1);
                        if(z==0||z==3){ok=false;break;}
                    }
                }
                if(ok)best=card(p);
            }
            if(!p)break;
        }
        assert(best<=4);
        total+=best;
    }
    return total;
}

int main(){
    vector<Graph> X[8],Y[8];
    X[0].push_back({});Y[0].push_back({});
    for(int i=1;i<=7;i++)X[i]=grow(X[i-1],i,true);
    for(int i=1;i<=6;i++)Y[i]=grow(Y[i-1],i,false);
    int tested=0,worst=0;
    for(auto& g:X[7]){
        array<int,7> col{};
        auto fill=[&](auto& self,int i,int used)->void{
            if(i==7){
                Masks mask{};
                for(int j=0;j<7;j++)for(int k=0;k<7;k++)if(g[j]>>k&1)
                    mask[j][k]=1<<((col[j]^col[k])-1);
                tested++;
                worst=max(worst,cost7(mask,127));
                return;
            }
            for(int c=0;c<4&&c<=used;c++){
                bool ok=true;
                for(int j=0;j<i;j++)if((g[i]>>j&1)&&col[j]==c)ok=false;
                if(ok){col[i]=c;self(self,i+1,max(used,c+1));}
            }
        };
        fill(fill,0,0);
    }
    assert(worst<=11);
    printf("Seven-position links %zu proper colourings %d worst cost %d\n",X[7].size(),tested,worst);
    for(int d=4;d<=5;d++){
        generated=saturated=obstructions=0;
        for(auto& x:X[d])for(auto& y:Y[10-d])test(x,y,d,10-d);
        printf("Degree %d completions %lld saturated %lld non-four-colourable %lld\n",d,generated,saturated,obstructions);
    }
    assert(obs.size()==11);
    tested=worst=0;
    for(int n=0;n<(int)obs.size();n++){
        auto g=obs[n];
        // Close the list under deleting an edge while remaining non-four-colourable.
        for(int i=0;i<11;i++)for(int j=0;j<i;j++)if(g[i]>>j&1){
            auto h=g;
            h[i]^=1<<j;h[j]^=1<<i;
            if(!colourable(h,11)&&none_of(obs.begin(),obs.end(),[&](const Graph& p){return iso(h,p,11);}))
                obs.push_back(h);
        }
        assert(n<int(sizeof(witness)/sizeof(*witness)));
        Masks mask{};
        int m=0,surplus=0;
        for(int i=0;i<11;i++)for(int j=i+1;j<11;j++){
            if(!(g[i]>>j&1)){assert(g[i]&g[j]);continue;}
            int z=witness[n][m++]-'0';
            assert(1<=z&&z<=7);
            mask[i][j]=mask[j][i]=z;surplus+=card(z)-1;
        }
        assert(!witness[n][m]&&surplus<=1&&29<=m&&m<=32);
        for(int i=0;i<11;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++){
            int a=mask[i][j],b=mask[i][k],c=mask[j][k];
            if(a&&b&&c)assert((a|b|c)==7&&!(a&b&c));
        }
        for(int b=0;b<2048;b++)if(independent(g,b)){
            assert(card(b)<=4);
            int free=2047^b;
            for(int v=b;v;v&=v-1)free&=~g[first(v)];
            for(int f=free;f;f=(f-1)&free)if(no_triangle(g,f)){
                assert(card(f)+2*card(b)<=8);
                if(!b&&card(f)==7){
                    tested++;
                    worst=max(worst,cost7(mask,f));
                }
            }
        }
    }
    assert(obs.size()==56&&worst<=9);
    printf("Order eleven non-four-colourable graphs %zu seven-position links %d worst cost %d\n",obs.size(),tested,worst);
}
