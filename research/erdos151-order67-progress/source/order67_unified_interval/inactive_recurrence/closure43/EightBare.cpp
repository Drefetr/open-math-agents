// Complete finite check for the eight exterior positions lemma. C++17.
// Unhit graphs are labelled by recursive maximum-degree deletion.
// Only the unordered pair of contact masks is used in each test.
// Repeated mask pairs are allowed.
#include <algorithm>
#include <array>
#include <map>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
namespace {
int pc(int x) { return __builtin_popcount(unsigned(x)); }
int adj[11]{},bare,order;
long long seen[12]{}, visited[12][9]{};


bool independent(int x) {
    for(int q=x;q;q&=q-1) if(adj[__builtin_ctz(unsigned(q))]&x) return false;
    return true;
}
bool triangleFree(int x) {
    if(bare && (x&3)==3)return false;
    for(int q=x;q;q&=q-1) {
        int i=__builtin_ctz(unsigned(q));
        if(!independent(adj[i]&x)) return false;
    }
    return true;
}
struct Pair {
    int a,b,cost;
    __uint128_t open; // four-sets having no triangle with either endpoint
};
// Representatives are a speed optimisation only. Reject a duplicate
// only after checking an explicit adjacency preserving permutation.
map<vector<int>,vector<array<int,11>>> reps;
long long classes[12];
bool fresh(int n) {
    vector<int> key;
    for(int i=0;i<n;i++){
        int tri=0;
        for(int j=0;j<n;j++)if(adj[i]>>j&1)tri+=pc(adj[i]&adj[j]);
        key.push_back(10000*(bare&&i<2)+100*pc(adj[i])+tri);
    }
    sort(key.begin(),key.end());
    for(const auto& saved:reps[key]){
        int perm[11]{};
        auto match=[&](auto&& self,int i,int used)->bool {
            if(i==n)return true;
            for(int j=0;j<n;j++)if(!(used>>j&1)&&pc(adj[i])==pc(saved[j])){
                if(bare&&((i<2)!=(j<2)))continue;
                bool ok=true;
                for(int k=0;k<i;k++)if((adj[i]>>k^saved[j]>>perm[k])&1){ok=false;break;}
                if(!ok)continue;
                perm[i]=j;
                if(self(self,i+1,used|(1<<j)))return true;
            }
            return false;
        };
        if(match(match,0,0))return false;
    }
    array<int,11> row{};
    copy_n(adj,n,row.begin());
    reps[key].push_back(row);
    classes[n]++;
    return true;
}
int threshold(int n) {
    if(order==24)return 8-2*(n-8)-1+bare;
    return n==10 ? 1 : 3+bare;
}
void residual(int n, const vector<int>& sets) {
    if(!fresh(n))return;
    int cap=order==24 ? 10 : 13;
    int degree[11]{},hits[11]{};
    int need=threshold(n);
    int budget=cap*n;
    for(int i=0;i<n;i++) {
        degree[i]=hits[i]=pc(adj[i]);
        if(hits[i]>5)return;
    }
    for(int i=0;i<n;i++)budget-=pc(adj[i]);
    vector<int> fours,fives;
    for(int s:sets) {
        if(pc(s)==4)fours.push_back(s);
        if(pc(s)==5)fives.push_back(s);
    }
    int N=1<<n;
    vector<bool> ind(N);
    for(int s=0;s<N;s++)ind[s]=independent(s);
    assert(fours.size()<=128);
    vector<__uint128_t> missed(N);
    for(int x=0;x<N;x++)for(int i=0;i<int(fours.size());i++)
        if(!(x&fours[i]))missed[x]|=__uint128_t(1)<<i;
    vector<Pair> rows;
    for(int a:sets)for(int b:sets)if(a<=b) {
        int cost=pc(a)+pc(b);

        bool ok=true;
        for(int s:fives)if(ind[s&a]&&ind[s&b]) {ok=false;break;}
        if(!ok)continue;
        __uint128_t mask=0;
        for(int i=0;i<int(fours.size());i++) {
            int s=fours[i];
            if(ind[s&a]&&ind[s&b])mask|=__uint128_t(1)<<i;
        }
        rows.push_back({a,b,cost,mask});
    }
    sort(rows.begin(),rows.end(),[](Pair p,Pair q) {
        return array<int,3>{p.cost,p.a,p.b}<array<int,3>{q.cost,q.a,q.b};
    });
    auto compatible=[&](Pair p,Pair q) {
        int cover=0;
        for(int x:{p.a,p.b}) for(int y:{q.a,q.b}) if(ind[x&y])cover|=x&y;
        return !(p.open&q.open&missed[cover]);
    };
    int prefix[8]{};
    auto dfs=[&](auto &&self,int depth,int from,int spent)->void {
        assert(0<=depth && depth<=8);
        visited[n][depth]++;
        assert(depth<need);
        for(int i=from;i<int(rows.size());i++) {
            if(spent+(need-depth)*rows[i].cost>budget)break;
            bool ok=true;
            for(int j=0;j<depth;j++)
                if(!compatible(rows[prefix[j]],rows[i])) {ok=false;break;}
            if(!ok)continue;
            prefix[depth]=i;
            for(int j=0;j<n;j++) {
                degree[j]+=((rows[i].a>>j)&1)+((rows[i].b>>j)&1);
                hits[j]+=((rows[i].a&rows[i].b)>>j)&1;
                if(degree[j]>cap||hits[j]>5)ok=false;
            }
            if(ok)self(self,depth+1,i,spent+rows[i].cost);
            for(int j=0;j<n;j++) {
                degree[j]-=((rows[i].a>>j)&1)+((rows[i].b>>j)&1);
                hits[j]-=((rows[i].a&rows[i].b)>>j)&1;
            }
        }
    };
    dfs(dfs,0,0,0);
}
void enumerate(int n,const vector<int>& sets) {
    assert((bare==0 || bare==1) && n>=0 && n<=10);
    seen[n]++;
    assert(n<10+bare);
    if(n>=order-16)residual(n,sets);
    vector<int> bigger;
    for(int neighbors=0;neighbors<(1<<n);neighbors++) {
        int d=pc(neighbors);
        bool ok=true;
        for(int i=2*bare;i<n;i++)if(pc(adj[i])+((neighbors>>i)&1)>d) {ok=false;break;}
        if(!ok || !triangleFree(neighbors))continue;
        bigger=sets;
        for(int s:sets)if(independent(neighbors&s)) {
            if(pc(s)==5) {ok=false;break;}
            bigger.push_back(s|(1<<n));
        }
        if(!ok)continue;
        adj[n]=neighbors;
        for(int i=0;i<n;i++)if(neighbors>>i&1)adj[i]|=1<<n;
        enumerate(n+1,bigger);
        for(int i=0;i<n;i++)adj[i]&=~(1<<n);
        adj[n]=0;
    }
}
}
int main(){
    for(order=24;order<=25;order++)for(bare=0;bare<=1;bare++) {
        reps.clear();
        for(int i=0;i<12;i++){
            classes[i]=0;
            seen[i]=0;
            for(auto& j:visited[i])j=0;
        }
        if(!bare)enumerate(0,{0});
        else{adj[0]=2;adj[1]=1;enumerate(2,{0,1,2});adj[0]=adj[1]=0;}
        for(int n=order-16;n<10+bare;n++){
            cout<<"order "<<order<<", bare "<<bare<<", unhit "<<n<<", graphs "<<seen[n]<<", classes "<<classes[n]<<", prefixes";
            for(int j=0;j<=threshold(n);j++)cout<<" "<<visited[n][j];
            cout<<endl;
        }
        assert(seen[8]==(bare?39641:11116)&&seen[9]==(bare?10432:792));
        assert(seen[10]==(bare?288:0));
    }
}
