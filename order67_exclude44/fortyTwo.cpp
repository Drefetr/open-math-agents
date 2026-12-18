#include <bits/stdc++.h>
using namespace std;
using V=vector<int>;using A=array<int,4>;
int pc(int x){return __builtin_popcount(x);}
int n,tot;
V adj,ind;vector<A> groups;vector<V> later;
// Mask of group vertices nonadjacent to every member of X.
int freeM(A p,int x){int m=0;for(int i=0;i<4;i++)if(p[i]>=0&&!(x&p[i]))m|=1<<i;return m;}
// Add every cross edge allowed by disjointness of W-neighbourhoods.
bool comp(A p,A q,int valid=15){
 int all[16]={};
 for(int i=0;i<4;i++)all[1<<i]=freeM(q,p[i]);
 for(int i=1;i<16;i++)all[i]=all[i&(i-1)]|all[i&-i];
 for(int x:ind){
 int a=freeM(p,x),b=freeM(q,x)&valid,need=5-pc(x);
 if(pc(a)+pc(b)<=need)continue;
 for(int h=a;h;h=(h-1)&a)if(pc(h)+pc(b&~all[h])>need)return false;
 }
 return true;
}
// Minimal edge sets meeting every pairwise independence demand.
struct Option{int edges;array<int,8> charge;};
map<pair<int,int>,vector<Option>> opts;
const vector<Option>& get(int pi,int qi){
 auto &out=opts[{pi,qi}];if(!out.empty())return out;
 A p=groups[pi],q=groups[qi];
 int allowed=0;
 for(int i=0;i<4;i++)if(p[i]>=0)allowed|=freeM(q,p[i])<<(4*i);
 V demands;
 for(int x:ind){
   int a=freeM(p,x),b=freeM(q,x);
   for(int u=a;u;u=(u-1)&a)for(int v=b;v;v=(v-1)&b){
     if(pc(x)+pc(u)+pc(v)!=6)continue;
     int need=0;
     for(int i=0;i<4;i++)if(u>>i&1)need|=v<<(4*i);
     demands.push_back(need);
   }
 }
 for(int e=allowed;;e=(e-1)&allowed){
   bool ok=true;int required=0;
   for(int m:demands){
     int h=m&e;if(!h){ok=false;break;}
     if(!(h&(h-1)))required|=h;
   }
   if(ok&&required==e){
     Option z={e,{}};
     for(int i=0;i<4;i++){
       z.charge[i]=max(0,pc(e&(15<<(4*i)))-1);
       z.charge[4+i]=max(0,pc(e&(0x1111<<i))-1);
     }
     out.push_back(z);
   }
   if(!e)break;
 }
 assert(!out.empty());return out;
}
int room[8],ids[10],target,length,passed;
struct Pair{int a,b;const vector<Option>* dom;V idx;};
using State=vector<Pair>;
int cap[40];
bool consistent(State& p){
 for(;;){
   int sum[40]={};unsigned long long nei[40]={};
   vector<array<int,8>> lower;
   for(auto &r:p){
     int common=65535;
     array<int,8> lo;lo.fill(4);
     for(int i:r.idx){
       auto &o=(*r.dom)[i];common&=o.edges;
       for(int j=0;j<8;j++)lo[j]=min(lo[j],o.charge[j]);
     }
     for(int j=0;j<4;j++){
       if((sum[r.a+j]+=lo[j])>cap[r.a+j])return false;
       if((sum[r.b+j]+=lo[j+4])>cap[r.b+j])return false;
       for(int t=0;t<4;t++)if(common>>(4*j+t)&1){
         nei[r.a+j]|=1ULL<<(r.b+t);nei[r.b+t]|=1ULL<<(r.a+j);
       }
     }
     lower.push_back(lo);
   }
   bool changed=false;
   for(int i=0;i<(int)p.size();i++){
     auto &r=p[i];auto &lo=lower[i];int forbidden=0;
     for(int j=0;j<4;j++)for(int t=0;t<4;t++)if(nei[r.a+j]&nei[r.b+t])forbidden|=1<<(4*j+t);
     auto it=remove_if(r.idx.begin(),r.idx.end(),[&](int k){
       auto &o=(*r.dom)[k];if(o.edges&forbidden)return true;
       for(int j=0;j<4;j++){
         if(sum[r.a+j]-lo[j]+o.charge[j]>cap[r.a+j])return true;
         if(sum[r.b+j]-lo[4+j]+o.charge[4+j]>cap[r.b+j])return true;
       }
       return false;
     });
     if(it==r.idx.begin())return false;
     if(it!=r.idx.end()){changed=true;r.idx.erase(it,r.idx.end());}
   }
   if(!changed)return true;
 }
}

// Every group met by an independent set costs one. If possible
// retain only groups contributing at least two vertices.
unsigned long long badAdj[40];
bool excess(unsigned long long left,int bound){
 if(bound<0)return true;
 if(!left)return false;
 int i=__builtin_ctzll(left)/4;int a=(left>>(4*i))&15;
 left^=(unsigned long long)a<<(4*i);
 for(int m=a;m;m=(m-1)&a)if(pc(m)>=2){
   auto z=left;
   for(int b=0;b<4;b++)if(m>>b&1)z&=~badAdj[i*4+b];
   if(excess(z,bound-pc(m)+1))return true;
 }
 return excess(left,bound);
}
int solved;
bool alpha(State& p){
 solved++;
 int remaining[40];copy(cap,cap+40,remaining);
 unsigned long long nei[40]={};
 for(auto &r:p){
   auto &e=(*r.dom)[r.idx[0]];
   for(int j=0;j<4;j++){
     remaining[r.a+j]-=e.charge[j];remaining[r.b+j]-=e.charge[j+4];
     for(int t=0;t<4;t++)if(e.edges>>(4*j+t)&1){
       nei[r.a+j]|=1ULL<<(r.b+t);nei[r.b+t]|=1ULL<<(r.a+j);
     }
   }
 }
 copy(nei,nei+40,badAdj);
 for(auto &r:p)for(int i=0;i<4;i++)for(int j=0;j<4;j++){
    int a=r.a+i,b=r.b+j;
    if(groups[ids[a/4]][i]&groups[ids[b/4]][j])continue;
    if(nei[a]&nei[b])continue;
    if(!remaining[a]&&(nei[a]&(15ULL<<r.b)))continue;
    if(!remaining[b]&&(nei[b]&(15ULL<<r.a)))continue;
    badAdj[a]|=1ULL<<b;badAdj[b]|=1ULL<<a;
 }
 for(int x:ind){
    unsigned long long left=0;
    for(int i=0;i<target;i++)left|=(unsigned long long)freeM(groups[ids[i]],x)<<(4*i);
    if(excess(left,3-pc(x)))return false;
 }
 return true;
}
bool dfs(State& p){
 if(!consistent(p))return false;
 int r=-1;
 for(int i=0;i<(int)p.size();i++)if(p[i].idx.size()>1&&(r<0||p[i].idx.size()<p[r].idx.size()))r=i;
 if(r<0)return alpha(p);
 for(int a:p[r].idx){State q=p;q[r].idx={a};if(dfs(q))return true;}
 return false;
}
bool feasible(int k){
 State p;
 for(int i=0;i<k;i++){
   auto a=groups[ids[i]];
   for(int x=0;x<4;x++)cap[4*i+x]=a[x]<0?0:3-pc(a[x]);
   for(int j=0;j<i;j++){
     auto &opt=get(ids[i],ids[j]);
     V idx(opt.size());iota(idx.begin(),idx.end(),0);
     p.push_back({4*i,4*j,&opt,move(idx)});
   }
 }
 if(!consistent(p))return false;
 passed++;
 if(n!=5)return true;
 return dfs(p);
}
int nQuad;
int delta(A p,int i){int c=0;for(int x:p)if(x>=0)c+=(x>>i)&1;return max(0,c-1);}
long long cnt[11];
void choose(const V& v,int k){
 cnt[k]++;
 if(k==length){bool ok=feasible(k);assert(!ok);return;}
 for(int i:v){
  if((i<nQuad)!=(k<target))continue;
  A a=groups[i];bool ok=true;
  for(int j=0;j<n;j++)if((room[j]-=delta(a,j))<0)ok=false;
  if(ok){
    V z;set_intersection(v.begin(),v.end(),later[i].begin(),later[i].end(),back_inserter(z));ids[k]=i;
    choose(z,k+1);
  }
  for(int j=0;j<n;j++)room[j]+=delta(a,j);
 }
}
void test(){
 tot++;groups.clear();
 target=16-2*n;length=(n==8?5:n==5?6:4);nQuad=0;
 for(int j=0;j<n;j++)room[j]=3-pc(adj[j]);
 for(int num:{4,3}){
  if((num==4&&!target)||(num==3&&target==length))continue;
  for(int a:ind)for(int b:ind)if(a<=b)for(int c:ind)if(b<=c)for(int d:ind)if((num==4&&d>=c)||(num==3&&d==0)){
    A p={a,b,c,num==4?d:-1};bool ok=true;
    for(int x:ind)if(pc(freeM(p,x))+pc(x)>4){ok=false;break;}
    for(int j=0;j<n;j++)if(delta(p,j)>room[j])ok=false;
    if(ok)groups.push_back(p);
  }
  if(num==4)nQuad=groups.size();
 }
 int m=groups.size();assert(m<=1600);later.assign(m,{});int e=0;
 cout<<n<<" "<<tot<<" "<<nQuad<<" "<<m<<flush;
 for(int i=0;i<m;i++)for(int j=i;j<m;j++)if(comp(groups[i],groups[j])){
   bool ok=true;
   for(int h=0;h<n;h++)if(delta(groups[i],h)+delta(groups[j],h)>room[h])ok=false;
   if(ok){later[i].push_back(j);e++;}
 }
 cout<<" "<<e<<flush;
 V v(m);iota(v.begin(),v.end(),0);
 memset(cnt,0,sizeof cnt);
 passed=solved=0;opts.clear();
 choose(v,0);cout<<" "<<cnt[length]<<" "<<passed<<" "<<solved<<endl;
}
// Nondecreasing degrees, then least adjacency list among degree ties.
bool canon(){
 V p(n);iota(p.begin(),p.end(),0);V d;
 for(int m:adj)d.push_back(pc(m));
 if(!is_sorted(d.begin(),d.end()))return false;
 do{
 bool good=true;
 for(int i=0;i<n;i++)if(d[p[i]]!=d[i]){good=false;break;}
 if(!good)continue;
 for(int i=0;i<n;i++){
   int x=0;for(int j=0;j<n;j++)if((adj[p[i]]>>p[j])&1)x|=1<<j;
   if(x<adj[i])return false;
   if(x>adj[i])break;
 }
 }while(next_permutation(p.begin(),p.end()));
 return true;
}
// ind stores all independent sets of the graph on the first i positions.
void rec(int i){
 if(i==n){if(canon())test();return;}
 int k=ind.size();
 for(int l=0;l<k;l++){
 int m=ind[l];bool ok=true;
 for(int j=0;j<k;j++)if(!(m&ind[j])){
   if(pc(ind[j])==3){ok=false;break;}
   ind.push_back(ind[j]|(1<<i));
 }
 if(ok){
 adj[i]=m;for(int j=0;j<i;j++)if(m>>j&1)adj[j]|=1<<i;
 rec(i+1);
 for(int j=0;j<i;j++)if(m>>j&1)adj[j]^=1<<i;
 }
 ind.resize(k);
 }
}
int main(){
 for(n=8;n>=5;n--){
   adj.assign(n,0);ind={0};tot=0;rec(0);
   assert(tot==(n==8?3:n==7?9:n==6?15:9));
 }
}
