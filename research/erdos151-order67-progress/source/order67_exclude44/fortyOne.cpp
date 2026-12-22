#include <bits/stdc++.h>
using namespace std;
using V=vector<int>;using A=array<int,4>;
int pc(int x){return __builtin_popcount(x);}
int n,tot;
V adj,ind;vector<A> groups;vector<V> later;
// Mask of group vertices nonadjacent to every member of X.
int freeM(A p,int x){int m=0;for(int i=0;i<4;i++)if(!(x&p[i]))m|=1<<i;return m;}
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
// Compute the minimum total and all minimal vectors of surplus incidence.
// For each independent X in W, a choice of 6-|X| available quad
// members across the two groups must contain a cross edge.
using D=array<int,8>;
map<pair<A,A>,vector<D>> opt;
int crossCost(A p,A q){
 int allowed=0;
 for(int i=0;i<4;i++)allowed|=freeM(q,p[i])<<(4*i);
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
 int ans=100;
 for(int e=allowed;;e=(e-1)&allowed){
   bool ok=true;
   for(int m:demands)if(!(m&e)){ok=false;break;}
   if(ok){
     int cost=0;
     for(int i=0;i<4;i++){
       cost+=max(0,pc(e&(15<<(4*i)))-1);
       cost+=max(0,pc(e&(0x1111<<i))-1);
     }
     ans=min(ans,cost);
     D z={};for(int i=0;i<4;i++)z[i]=max(0,pc(e&(15<<(4*i)))-1),z[4+i]=max(0,pc(e&(0x1111<<i))-1);
     auto &l=opt[{p,q}];
     bool skip=false;
     for(auto y:l){bool smaller=true;for(int i=0;i<8;i++)if(y[i]>z[i])smaller=false;if(smaller){skip=true;break;}}
     if(!skip){
       l.erase(remove_if(l.begin(),l.end(),[&](D y){for(int i=0;i<8;i++)if(y[i]<z[i])return false;return true;}),l.end());
       l.push_back(z);
     }
   }
   if(!e)break;
 }
 assert(ans<100);
 return ans;
}
int room[8],ids[10],target;long long leaves;
int cache[1000][1000],surv,mnpass,full;
using P=tuple<int,int,const vector<D>*>;
vector<P> todo;
int cap[40];
bool search(int a){
 if(a==(int)todo.size())return true;
 // choose pair with fewest possible
 int mn=100000,j=a;
 for(int i=a;i<(int)todo.size();i++){
   auto [u,v,o]=todo[i];int c=0;
   for(auto z:*o){
    bool ok=true;
    for(int k=0;k<4;k++)if(z[k]>cap[u+k]||z[k+4]>cap[v+k]){ok=false;break;}
    c+=ok;
   }
   if(c<mn)j=i,mn=c;
   if(!mn)return false;
 }
 swap(todo[a],todo[j]);
 auto [u,v,o]=todo[a];
 for(auto z:*o){
   bool ok=true;
   for(int k=0;k<4;k++)if(z[k]>cap[u+k]||z[k+4]>cap[v+k]){ok=false;break;}
   if(!ok)continue;
   for(int k=0;k<4;k++)cap[u+k]-=z[k],cap[v+k]-=z[4+k];
   if(search(a+1))return true;
   for(int k=0;k<4;k++)cap[u+k]+=z[k],cap[v+k]+=z[4+k];
 }
 return false;
}
bool checkC(){
 todo.clear();
 int need[40]={};
 for(int i=0;i<target;i++){
  A p=groups[ids[i]];
  for(int k=0;k<4;k++)cap[4*i+k]=3-pc(p[k]);
  for(int j=0;j<i;j++){
    A q=groups[ids[j]];
    auto& list=opt.at({p,q});assert(list.size());todo.emplace_back(4*i,4*j,&list);
    D l;l.fill(4);for(auto z:list)for(int d=0;d<8;d++)l[d]=min(l[d],z[d]);
    for(int k=0;k<4;k++)need[4*i+k]+=l[k],need[4*j+k]+=l[k+4];
  }
 }
 for(int i=0;i<4*target;i++)if(need[i]>cap[i])return false;
 mnpass++;
 return search(0);
}
int check(){
 int left=12*target;
 for(int i=0;i<target;i++){
   for(int x:groups[ids[i]])left-=pc(x);
   for(int j=0;j<i;j++){
     int a=ids[i],b=ids[j];
     if(!cache[a][b])cache[a][b]=1+crossCost(groups[a],groups[b]);
     left-=cache[a][b]-1;
   }
 }
 return left;
}
void clique(const V& v,int k){
 if(!k){leaves++;if(check()>=0){surv++;if(checkC())full++;}return;}
 // Every remaining quad meets each W vertex and has >= n+1 incidences.
 if(*min_element(room,room+n)<k||accumulate(room,room+n,0)<k*(n+1))return;
 for(int i:v){
   for(int x:groups[i])for(int j=0;j<n;j++)if(x>>j&1)--room[j];
   if(*min_element(room,room+n)>=k-1){
      V z;set_intersection(v.begin(),v.end(),later[i].begin(),later[i].end(),back_inserter(z));
      ids[k-1]=i;
      clique(z,k-1);
   }
   for(int x:groups[i])for(int j=0;j<n;j++)if(x>>j&1)++room[j];
 }
}
void checkEight(){
 int survived=0;
 for(A p:groups){
   for(int a:ind)for(int b:ind)if(a<=b)for(int c:ind)if(b<=c){
     A q={a,b,c,0}; // use positions 0,1,2 only
     bool ok=true;
     for(int x:ind)if(pc(freeM(q,x)&7)+pc(x)>4){ok=false;break;}
     for(int i=0;i<n;i++){
       int u=0,v=0;
       for(int m:p)u+=(m>>i)&1;
       for(int m:q)v+=(m>>i)&1;
       if(pc(adj[i])+max(0,u-1)+max(0,v-1)>3)ok=false;
     }
     if(ok&&comp(p,q,7))survived++;
   }
 }
 cout<<n<<" "<<tot<<" "<<groups.size()<<" "<<survived<<endl;
 assert(!survived);
}
void test(){
 tot++;
 groups.clear();
 for(int a:ind)for(int b:ind)if(a<=b)for(int c:ind)if(b<=c)for(int d:ind)if(c<=d){
   A p={a,b,c,d};bool ok=true;
   for(int x:ind)if(pc(freeM(p,x))+pc(x)>4){ok=false;break;}
   if(ok){
     int incidences=0;for(int e:p)incidences+=pc(e);
     assert(incidences>=n+1);
     groups.push_back(p);
   }
 }
 if(n==8){checkEight();return;}
 int m=groups.size();assert(m<=1000);later.assign(m,{});int e=0;
 for(int i=0;i<m;i++)for(int j=i;j<m;j++)if(comp(groups[i],groups[j])){later[i].push_back(j);e++;}
 V v(m);iota(v.begin(),v.end(),0);
 target=7;
 for(int j=0;j<n;j++)room[j]=3+target-pc(adj[j]);
 memset(cache,0,sizeof cache);mnpass=full=surv=0;leaves=0;opt.clear();clique(v,target);assert(!full);
 cout<<n<<" "<<tot<<" "<<m<<" "<<e<<" "<<leaves<<" "<<surv<<" "<<mnpass<<" "<<full<<endl;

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
int main(){for(n=8;n>=5;n-=3){adj.assign(n,0);ind={0};tot=0;rec(0);assert(tot==(n==5?9:3));}}
