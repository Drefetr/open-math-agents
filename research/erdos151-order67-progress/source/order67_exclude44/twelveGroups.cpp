#include <bits/stdc++.h>
using namespace std;
using V=vector<int>;
int pc(int x){return __builtin_popcount(x);}
int n,tot;
V adj,ind;
int order;int groupSize,used[12],hits[4096],room[12],available;
V independent;
long long counts[6];
int minimumCost[6];
// Build one private group in nondecreasing order of mask index.
void build(int k,int start){
 if(k==groupSize){
   int cost=0;for(int c:used)cost+=max(0,c-1);
   counts[k]++;minimumCost[k]=min(minimumCost[k],cost);
   assert(k<5&&cost>=(k==3?1:4));
   return;
 }
 for(int j=start;j<(int)independent.size();j++){
   int m=independent[j];bool ok=true;
   for(int i=0;i<12;i++)if((m>>i&1)&&used[i]>room[i])ok=false;
   if(!ok)continue;
   for(int x:independent)if(!(x&m)&&hits[x]+1+pc(x)>5){ok=false;break;}
   if(!ok)continue;
   for(int i=0;i<12;i++)if(m>>i&1)used[i]++;
   for(int x:independent)if(!(x&m))hits[x]++;
   build(k+1,j);
   for(int i=0;i<12;i++)if(m>>i&1)used[i]--;
   for(int x:independent)if(!(x&m))hits[x]--;
 }
}
int countW;
void retain(const V&a){
   countW++;available=0;
   for(int i=0;i<12;i++)available+=room[i]=4-pc(a[i]);
   assert(available<=8);
   independent.clear();
   for(int x=0;x<4096;x++){
      bool ok=true;
      for(int i=0;i<12;i++)if((x>>i&1)&&(a[i]&x))ok=false;
      if(ok){assert(pc(x)<=4);independent.push_back(x);}
   }
   sort(independent.begin(),independent.end(),[](int x,int y){return pc(x)!=pc(y)?pc(x)>pc(y):x<y;});
   cout<<countW<<" "<<available;
   for(groupSize=3;groupSize<=5;groupSize++){
      counts[groupSize]=0;minimumCost[groupSize]=100;
      build(0,0);
      cout<<" "<<counts[groupSize]<<" "<<(counts[groupSize]?minimumCost[groupSize]:-1);
   }
   cout<<endl;
}
void test(){
 tot++;int d=order-1-n;
 V g=adj;g.resize(order);for(int i=n;i<order-1;i++)g[i]=1<<(order-1),g[order-1]|=1<<i;
 function<void(int,int)> step=[&](int k,int l){
    if(k==d){
      for(int i=0;i<n;i++)if(pc(g[i])<d||pc(g[i])>4)return;
      for(int s:ind){
        int t=pc(s);for(int i=n;i<order-1;i++)if(!(s&g[i]))t++;
        if(t>4)return;
      }
      retain(g);return;
    }
    for(int r=l;r<(int)ind.size();r++){
      int b=ind[r];if(pc(b)<d-1)continue;
      bool ok=true;for(int i=0;i<n;i++)if((b>>i)&1)if(pc(g[i])==4)ok=false;
      if(!ok)continue;
      for(int i=0;i<n;i++)if(b>>i&1)g[i]|=1<<(n+k);
      g[n+k]|=b;step(k+1,r);g[n+k]^=b;
      for(int i=0;i<n;i++)if(b>>i&1)g[i]^=1<<(n+k);
    }
 };
 step(0,0);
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
 order=12;
 for(n=8;n>=7;n--){
   adj.assign(n,0);ind={0};tot=0;rec(0);
   assert(tot==(n==8?3:9));
 }
 assert(countW==77);
}
