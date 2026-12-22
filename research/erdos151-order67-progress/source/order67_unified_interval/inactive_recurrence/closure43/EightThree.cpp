// Complete finite check for the eight exterior positions lemma. C++17.
// Unhit graphs are labelled by recursive maximum-degree deletion.
// Only the unordered pair of contact masks is used in each test.
// Repeated mask pairs are allowed.
#include <algorithm>
#include <array>
#include <map>
#include <bitset>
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
int adj[13]{},bare,order,rim,forbid[13]{};
long long seen[13]{}, visited[13][9]{};


bool independent(int x) {
    for(int q=x;q;q&=q-1) if(adj[__builtin_ctz(unsigned(q))]&x) return false;
    return true;
}
bool triangleFree(int x) {
    for(int i=0;i<rim;i++)if((x>>i&1)&&(x&forbid[i]))return false;
    for(int q=x;q;q&=q-1) {
        int i=__builtin_ctz(unsigned(q));
        if(!independent(adj[i]&x)) return false;
    }
    return true;
}
struct Pair {
    int a,b,cost;
    bitset<512> open; // four-sets having no triangle with either endpoint
};
// Representatives are a speed optimisation only. Reject a duplicate
// only after checking an explicit adjacency preserving permutation.
map<vector<int>,vector<array<int,13>>> reps;
long long classes[13];
bool fresh(int n) {
    vector<int> key;
    for(int i=0;i<n;i++){
        int tri=0;
        for(int j=0;j<n;j++)if(adj[i]>>j&1)tri+=pc(adj[i]&adj[j]);
        key.push_back(10000*pc(forbid[i])+100*pc(adj[i])+tri);
    }
    sort(key.begin(),key.end());
    for(const auto& saved:reps[key]){
        int perm[13]{};
        auto match=[&](auto&& self,int i,int used)->bool {
            if(i==n)return true;
            for(int j=0;j<n;j++)if(!(used>>j&1)&&pc(adj[i])==pc(saved[j])){
                if(pc(forbid[i])!=pc(forbid[j]))continue;
                bool ok=true;
                for(int k=0;k<i;k++)if(((adj[i]>>k^saved[j]>>perm[k])|(forbid[i]>>k^forbid[j]>>perm[k]))&1){ok=false;break;}
                if(!ok)continue;
                perm[i]=j;
                if(self(self,i+1,used|(1<<j)))return true;
            }
            return false;
        };
        if(match(match,0,0))return false;
    }
    array<int,13> row{};
    copy_n(adj,n,row.begin());
    reps[key].push_back(row);
    classes[n]++;
    return true;
}
int threshold(int n) {
    return (bare==3?8:6)-2*(n-9);
}
void residual(int n, const vector<int>& sets) {
    if(!fresh(n))return;
    int cap=12;
    int degree[13]{},hits[13]{};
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
    assert(fours.size()<=512);
    vector<bitset<512>> missed(N);
    for(int x=0;x<N;x++)for(int i=0;i<int(fours.size());i++)
        if(!(x&fours[i]))missed[x].set(i);
    vector<Pair> rows;
    for(int a:sets)for(int b:sets)if(a<=b) {
        int cost=pc(a)+pc(b);

        bool ok=true;
        for(int s:fives)if(ind[s&a]&&ind[s&b]) {ok=false;break;}
        if(!ok)continue;
        bitset<512> mask=0;
        for(int i=0;i<int(fours.size());i++) {
            int s=fours[i];
            if(ind[s&a]&&ind[s&b])mask.set(i);
        }
        rows.push_back({a,b,cost,mask});
    }
    sort(rows.begin(),rows.end(),[](const Pair& p,const Pair& q) {
        return array<int,3>{p.cost,p.a,p.b}<array<int,3>{q.cost,q.a,q.b};
    });
    auto compatible=[&](const Pair& p,const Pair& q) {
        int cover=0;
        for(int x:{p.a,p.b}) for(int y:{q.a,q.b}) if(ind[x&y])cover|=x&y;
        return !(p.open&q.open&missed[cover]).any();
    };

    using Index=vector<int>;
    Index all;
    for(int i=0;i<int(rows.size());i++)all.push_back(i);
    auto dfs=[&](auto &&self,int depth,const Index& cand,int spent)->void {
        visited[n][depth]++;
        assert(depth<need);
        for(int i:cand) {
            if(spent+(need-depth)*rows[i].cost>budget)break;
            bool ok=true;
            for(int j=0;j<n;j++) {
                degree[j]+=((rows[i].a>>j)&1)+((rows[i].b>>j)&1);
                hits[j]+=((rows[i].a&rows[i].b)>>j)&1;
                if(degree[j]>cap||hits[j]>5)ok=false;
                if(n==9&&bare==3&&degree[j]+2*(need-depth-1)<8+pc(forbid[j]))ok=false;
            }
            if(ok){
                Index next;
                for(int j:cand)if(i<=j&&compatible(rows[i],rows[j]))next.push_back(j);
                self(self,depth+1,next,spent+rows[i].cost);
            }
            for(int j=0;j<n;j++) {
                degree[j]-=((rows[i].a>>j)&1)+((rows[i].b>>j)&1);
                hits[j]-=((rows[i].a&rows[i].b)>>j)&1;
            }
        }
    };
    dfs(dfs,0,all,0);
}
void enumerate(int n,const vector<int>& sets) {
    seen[n]++;
    assert(n<11);
    if(n>=order-16)residual(n,sets);
    vector<int> bigger;
    for(int neighbors=0;neighbors<(1<<n);neighbors++) {
        int d=pc(neighbors);
        bool ok=true;
        for(int i=rim;i<n;i++)if(pc(adj[i])+((neighbors>>i)&1)>d) {ok=false;break;}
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


void bases(int slot=0){
    if(slot==rim*rim){
        if(!fresh(rim))return;
        vector<int> sets;
        for(int x=0;x<(1<<rim);x++)if(triangleFree(x))sets.push_back(x);
        enumerate(rim,sets);
        return;
    }
    int i=slot/rim,j=slot%rim;
    bases(slot+1);
    if(i>=j || adj[i]>>j&1)return;
    if((forbid[i]&adj[j]) || (forbid[j]&adj[i]))return;
    if(!independent(adj[i]&adj[j]))return;
    adj[i]|=1<<j;adj[j]|=1<<i;
    bases(slot+1);
    adj[i]&=~(1<<j);adj[j]&=~(1<<i);
}
int main(){
    order=25;
    for(int kind=0;kind<=5;kind++) {
        bare=kind<4?3:2;
        rim=kind==0?4:(kind<4?3+kind:kind-1);
        reps.clear();
        for(int i=0;i<13;i++){
            adj[i]=forbid[i]=0;
            classes[i]=0;
            seen[i]=0;
            for(auto& j:visited[i])j=0;
        }
        auto mark=[](int i,int j){forbid[i]|=1<<j;forbid[j]|=1<<i;};
        mark(0,1);
        if(kind==0) {mark(0,2);mark(0,3);}
        if(kind==1) {mark(1,2);mark(2,3);}
        if(kind==2) {mark(0,2);mark(3,4);}
        if(kind==3) {mark(2,3);mark(4,5);}
        if(kind==4)mark(0,2);
        if(kind==5)mark(2,3);
        for(int i=0;i<rim;i++)adj[i]=forbid[i];
        bases();
        for(int n=order-16;n<11;n++){
            cout<<"order "<<order<<", bare "<<bare<<", kind "<<kind<<", unhit "<<n<<", graphs "<<seen[n]<<", classes "<<classes[n]<<", prefixes";
            for(int j=0;j<=threshold(n);j++)cout<<" "<<visited[n][j];
            cout<<endl;
        }
    }
}
