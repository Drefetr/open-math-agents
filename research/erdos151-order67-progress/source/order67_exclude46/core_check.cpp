// Input: headerless graph6 on 10 or 11 vertices, as produced by geng -k.
// Positive witness searches have finite budgets. Failure never discards a graph.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
int n, adj[11], head[11], chosen[11], budget;
struct Triangle {int a,b,c;};
vector<Triangle> triangles;
void check(bool b){if(!b)throw runtime_error("invalid certificate or input");}
int sizeOf(int m){return __builtin_popcount(m);}
int bit(int i){return 1<<i;}
bool edge(int i,int j){return adj[i]&bit(j);}
U readGraph(const string& line){
    check(line.size()==size_t(1+(n*(n-1)/2+5)/6) && line[0]==63+n);
    U code=0;
    fill(adj,adj+n,0);
    triangles.clear();
    for(int i=0,k=0;i<n;i++)for(int j=0;j<i;j++,k++){
        if(!(((line[1+k/6]-63)>>(5-k%6))&1))continue;
        code|=U(1)<<k;
        adj[i]|=bit(j);adj[j]|=bit(i);
        for(int m=adj[i]&adj[j];m;m&=m-1)
            triangles.push_back({i,j,__builtin_ctz(m)});
    }
    return code;
}
bool triangleFree(int m){
    for(auto [a,b,c]:triangles)if((m>>a&1)&&(m>>b&1)&&(m>>c&1))return false;
    return true;
}
// Search heuristically for an orientation. allowed = -1 forbids all conflicts.
bool extend(int t,int allowed){
    if(--budget<=0)return false;
    while(t<(int)triangles.size()){
        auto [a,b,c]=triangles[t];
        if(!(chosen[a]&(bit(b)|bit(c)))&&!(chosen[b]&bit(c)))break;
        ++t;
    }
    if(t==(int)triangles.size())return true;
    auto [a,b,c]=triangles[t];
    for(int x:{a,b,c})if(head[x]<0)for(int y:{a,b,c}){
        if(x==y||(chosen[x]&chosen[y]))continue;
        bool ok=true;
        for(int w=0;w<n;w++){
            int z=head[w];
            if(z<0||w==y||z==y||z==x||!edge(x,w)||edge(x,z)||edge(y,w))continue;
            if((bit(x)|bit(y)|bit(w)|bit(z))!=allowed){ok=false;break;}
        }
        if(!ok)continue;
        head[x]=y; chosen[x]|=bit(y);chosen[y]|=bit(x);
        if(extend(t+1,allowed))return true;
        head[x]=-1;chosen[x]^=bit(y);chosen[y]^=bit(x);
    }
    return false;
}
// Reconstruct the red graph independently. Check both colours directly.
// For each blue edge with two outgoing arrows, test the whole endpoint set.
void verify(int allowed){
    int red[11]={};
    for(int i=0;i<n;i++)if(head[i]>=0){
        check(head[i]<n&&edge(i,head[i]));
        red[i]|=bit(head[i]);red[head[i]]|=bit(i);
    }
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(edge(i,j)){
        if(red[i]&bit(j))check(!(red[i]&red[j]));
        else{
            check(!(adj[i]&adj[j]&~(red[i]|red[j])));
            if(head[i]<0||head[j]<0)continue;
            int mask=bit(i)|bit(j)|bit(head[i])|bit(head[j]);
            if(triangleFree(mask))check(mask==allowed);
        }
    }
}
bool orient(int allowed,int limit){
    budget=limit;
    fill(head,head+n,-1);fill(chosen,chosen+n,0);
    if(!extend(0,allowed))return false;
    verify(allowed);
    return true;
}
bool tripartite(){
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++){
        int m=adj[i]&adj[j]&adj[k];
        if(sizeOf(m)<6)continue;
        for(int p=m;p;p&=p-1)for(int q=p&(p-1);q;q&=q-1)for(int r=q&(q-1);r;r&=r-1)
            if(sizeOf(m&adj[__builtin_ctz(p)]&adj[__builtin_ctz(q)]&adj[__builtin_ctz(r)])>=3)
                return true;
    }
    return false;
}
// An eleven-vertex residual with an orientation having one possible conflict
// forces a neighbour of the pivot to contain that four-set in its neighbourhood.
bool overload(int limit,vector<int>& forced){
    forced.clear();
    vector<int> rows;
    for(int m=0;m<bit(n);m++){
        if(sizeOf(m)<4||sizeOf(m)>6||!triangleFree(m))continue;
        rows.push_back(m);
        if(sizeOf(m)!=4)continue;
        bool possible=false;
        for(int i=0;i<n;i++)if(m&bit(i))for(int j=0;j<i;j++)if((m&bit(j))&&edge(i,j)){
            if((adj[i]&~adj[j]&m&~bit(j))&&(adj[j]&~adj[i]&m&~bit(i)))possible=true;
        }
        if(possible&&orient(m,limit))forced.push_back(m);
    }
    for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
        if(i!=j&&!edge(i,j))continue;
        int mask=bit(i)|bit(j);
        int cap=i==j?9-sizeOf(adj[i]):5-sizeOf(adj[i]&adj[j]);
        int required=0,best=0;
        for(int f:forced)if((f&mask)==mask)required++;
        if(!required)continue;
        for(int r:rows)if((r&mask)==mask){
            int count=0;
            for(int f:forced)if((f&mask)==mask&&!(f&~r))count++;
            best=max(best,count);
        }
        if(required>cap*best)return true;
    }
    return false;
}
int main(int argc,char**argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    check(argc==2);n=stoi(argv[1]);check(n==10||n==11);
    string line;
    long long count=0,plain=0,part=0,over=0,other=0;
    vector<int> forced;
    while(cin>>line){
        U code=readGraph(line);
        count++;
        if(orient(-1,1500)){plain++;continue;}
        if(tripartite()){part++;continue;}
        if(orient(-1,30000)){plain++;continue;}
        forced.clear();
        if(n==10){
            if(orient(-1,30000000)){plain++;continue;}
        }else{
            if(overload(3000,forced)){over++;continue;}
            if(__builtin_popcountll(code)<=30){
                if(orient(-1,1000000)){plain++;continue;}
                if(overload(300000,forced)){over++;continue;}
            }
        }
        other++;
        cout<<code;
        for(int f:forced)cout<<" "<<f;
        cout<<"\n";
    }
    check(cin.eof()&&count>0);
    cerr<<count<<" "<<plain<<" "<<part<<" "<<over<<" "<<other<<endl;
}
