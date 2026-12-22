#include <bits/stdc++.h>
using namespace std;
using V=vector<int>;using A=array<int,4>;
int pc(int x){return __builtin_popcount(x);}
int n,tot;
V adj,ind;vector<A> groups;vector<V> later;
// Mask of group vertices nonadjacent to every member of X.
int freeM(A p,int x){int m=0;for(int i=0;i<4;i++)if(!(x&p[i]))m|=1<<i;return m;}
// Add every cross edge allowed by disjointness of W-neighbourhoods.
bool comp(A p,A q){
 int all[16]={};
 for(int i=0;i<4;i++)all[1<<i]=freeM(q,p[i]);
 for(int i=1;i<16;i++)all[i]=all[i&(i-1)]|all[i&-i];
 for(int x:ind){
 int a=freeM(p,x),b=freeM(q,x),need=5-pc(x);
 if(pc(a)+pc(b)<=need)continue;
 for(int h=a;h;h=(h-1)&a)if(pc(h)+pc(b&~all[h])>need)return false;
 }
 return true;
}
// The ordered lists include self when identical groups can coexist.
int room[8];
bool clique(const V& v,int k){
 if(k==0)return true;
 for(int i:v){
 V z;set_intersection(v.begin(),v.end(),later[i].begin(),later[i].end(),back_inserter(z));
 bool ok=true;
 for(int x:groups[i])for(int j=0;j<n;j++)if(x>>j&1)if(--room[j]<0)ok=false;
 if(ok&&clique(z,k-1))return true;
 for(int x:groups[i])for(int j=0;j<n;j++)if(x>>j&1)++room[j];
 }
 return false;
}
void test(){
 tot++;
 groups.clear();
 for(int a:ind)for(int b:ind)if(a<=b)for(int c:ind)if(b<=c)for(int d:ind)if(c<=d){
   A p={a,b,c,d};bool ok=true;
   for(int x:ind)if(pc(freeM(p,x))+pc(x)>4){ok=false;break;}
   if(ok)groups.push_back(p);
 }
 int m=groups.size();later.assign(m,{});int e=0;
 for(int i=0;i<m;i++)for(int j=i;j<m;j++)if(comp(groups[i],groups[j])){later[i].push_back(j);e++;}
 V v(m);iota(v.begin(),v.end(),0);
 for(int j=0;j<n;j++)room[j]=13-pc(adj[j]);
 bool possible=clique(v,n==8?2:n==7?3:8);
 cout<<n<<" "<<tot<<" "<<m<<" "<<e<<" "<<possible<<endl;
 assert(!possible);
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
int main(){for(n=8;n>=6;n--){adj.assign(n,0);ind={0};tot=0;rec(0);assert(tot==(n==8?3:n==7?9:15));}}
