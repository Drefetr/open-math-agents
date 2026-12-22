// Independent low leaves around a safe exterior eight. Compile with C++17.
// No census file or optimisation software is used.
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
#include <tuple>
using namespace std;

using Graph = vector<int>;
static int card(int m) { return __builtin_popcount(m); }
static bool independent(const Graph& G, int m) {
    for(int t=m;t;t&=t-1) if(G[__builtin_ctz(t)]&m) return false;
    return true;
}
static bool triangle_free(const Graph& G,int m) {
    for(int t=m;t;t&=t-1)
        if(!independent(G,G[__builtin_ctz(t)]&m)) return false;
    return true;
}

// Search for an explicit isomorphism before dropping a labelling.
static bool same(const Graph& G,const Graph& H,int u, int used,int perm[]) {
    if(u==int(G.size())) return true;
    for(int v=0;v<int(G.size());++v) {
        if((used>>v&1)||card(G[u])!=card(H[v])) continue;
        bool fit=true;
        for(int i=0;i<u;++i)
            if((G[u]>>i&1)!=(H[v]>>perm[i]&1)) fit=false;
        perm[u]=v;
        if(fit&&same(G,H,u+1,used|(1<<v),perm)) return true;
    }
    return false;
}
static vector<Graph> extend(const vector<Graph>& before) {
    vector<Graph> after;
    for(const auto& G:before) {
        const int n=G.size();
        vector<int> fives;
        for(int p=0;p<(1<<n);++p)
            if(card(p)==5&&triangle_free(G,p)) fives.push_back(p);
        for(int m=0;m<(1<<n);++m) {
            // Last vertex has maximum degree. Delete such a vertex to
            // see that every isomorphism type is reached.
            bool fit=true;
            for(int i=0;i<n;++i) if(card(G[i])+(m>>i&1)>card(m)) fit=false;
            if(!fit||!triangle_free(G,m)) continue;
            for(int p:fives) if(independent(G,p&m)) {fit=false;break;}
            if(!fit) continue;
            auto H=G; H.push_back(m);
            for(int i=0;i<n;++i) if(m>>i&1) H[i]|=1<<n;
            int perm[10];
            for(const auto& K:after) if(same(H,K,0,0,perm)) {fit=false;break;}
            if(fit) after.push_back(H);
        }
    }
    return after;
}

using Sets = bitset<256>;
struct Pair {
    int x,y,cost;
    Sets missed;
};
static int triples[10], masks[10], pairs[10], hits[10];
static long long visited[9],cases[9];

// A necessary test for two simultaneously restored independent pairs.
// The two pairs need not be independent of each other.
static bool compatible(const Graph& G,const Pair& p,const Pair& q,const vector<int>& fours) {
    const auto common=p.missed&q.missed;
    if(common.none()) return true;
    int can_hit=0;
    for(int a:{p.x,p.y}) for(int b:{q.x,q.y})
        if(independent(G,a&b)) can_hit|=a&b;
    for(int i=0;i<int(fours.size());++i)
        if(common[i]&&!(fours[i]&can_hit)) return false;
    return true;
}

static int deg[10], degree_cap;
static bool room(int x,int y,int n,int dir) {
    bool ok=true;
    for(int i=0;i<n;i++){
        deg[i]+=dir*((x>>i&1)+(y>>i&1));
        if(deg[i]>degree_cap) ok=false;
    }
    return ok;
}
// Choose the cheapest remaining pair first. Ties have a fixed order.
// Repeating a pattern is allowed if compatible with itself.
static bool fits(const Graph& G,const vector<Pair>& list,const vector<int>& fours,
                 int need,int budget,const vector<int>& possible,int level) {
    ++visited[level];
    if(need==0) return true;
    for(int i:possible) {
        if(need*list[i].cost>budget) break;
        if(!room(list[i].x,list[i].y,G.size(),1)){
            room(list[i].x,list[i].y,G.size(),-1);
            continue;
        }
        vector<int> next;
        for(int j:possible) if(i<=j&&compatible(G,list[i],list[j],fours)) next.push_back(j);
        bool yes=fits(G,list,fours,need-1,budget-list[i].cost,next,level+1);
        room(list[i].x,list[i].y,G.size(),-1);
        if(yes) return true;
    }
    return false;
}

static void check(const Graph& G, int bound) {
    degree_cap=bound;
    const int n=G.size();
    const int cap=degree_cap*n-accumulate(G.begin(),G.end(),0,[](int s,int x){return s+card(x);});
    vector<int> V,F[6];
    for(int p=0;p<(1<<n);++p) if(triangle_free(G,p)) {
        assert(card(p)<=5);
        F[card(p)].push_back(p);
        V.push_back(p);
    }
    vector<Sets> miss[6];
    for(int s=3;s<=5;++s) {
        assert(F[s].size()<=256);
        miss[s].resize(1<<n);
        for(int p:V) for(int i=0;i<int(F[s].size());++i)
            miss[s][p][i]=independent(G,p&F[s][i]);
    }
    vector<Pair> P; vector<array<int,3>> triplesList;
    int triple=999;
    masks[n]+=V.size();
    for(int x:V) for(int y:V) if(x<=y&&(miss[5][x]&miss[5][y]).none()) {
        P.push_back({x,y,card(x)+card(y),miss[4][x]&miss[4][y]});
        for(int z:V) if(y<=z&&((miss[5][x]|miss[5][y])&miss[5][z]).none()
                              &&(miss[4][x]&miss[4][y]&miss[4][z]).none()) {
            ++triples[n]; triplesList.push_back({x,y,z});
            triple=min(triple,card(x)+card(y)+card(z));
            // Try every fourth mask. Even the necessary test below,
            // restricted to pairs and all four, rules out quadruples.
            for(int w:V) if(z<=w&&((miss[5][x]|miss[5][y]|miss[5][z])&miss[5][w]).none())
               assert((miss[3][x]&miss[3][y]&miss[3][z]&miss[3][w]).any());
        }
    }
    if(triple<999) ++hits[n];
    pairs[n]+=P.size();
    sort(P.begin(),P.end(),[](const Pair& x,const Pair& y){
        return tie(x.cost,x.x,x.y)<tie(y.cost,y.x,y.y);
    });
    if(n==9)assert(triple==999);
    assert(triple>=13);
    vector<int> all(P.size());
    iota(all.begin(),all.end(),0);
    for(int i=0;i<n;i++) deg[i]=card(G[i]);
    auto trial=[&](auto&& self,int k,int left,int start,const vector<int>& cand)->void{
        // exclude 11 private leaves on 9, or 15/16/17 on 8.
        int need=max(0,(n==9?3:degree_cap-3)-2*k);
        ++cases[k];
        if(k+need<=8) assert(!fits(G,P,F[4],need,left,cand,0));
        // With k triples, P private vertices need at least P-8-2k
        // doubles. Repetition of triples and ignoring their mutual
        // incompatibilities enlarge this search.
        for(int i=start;i<int(triplesList.size());i++){
            auto q=triplesList[i];int fee=card(q[0])+card(q[1])+card(q[2]);
            if(fee>left) continue;
            bool r=room(q[0],q[1],n,1);
            if(room(q[2],0,n,1)&&r){
              vector<int> next;
              for(int j:cand){
                  bool ok=true;
                  for(int t=0;t<3;t++){
                      int x=q[t],y=q[(t+1)%3];
                      if(!compatible(G,Pair{x,y,0,miss[4][x]&miss[4][y]},P[j],F[4])) ok=false;
                  }
                  if(ok) next.push_back(j);
              }
              self(self,k+1,left-fee,i,next);
            }
            room(q[0],q[1],n,-1);room(q[2],0,n,-1);
        }
    };
    trial(trial,0,cap,0,all);
}
int main() {
    vector<Graph> now(1),bases;
    for(int n=1;n<=10;++n) {
        now=extend(now);
        cout<<n<<" bases "<<now.size()<<endl;
        if(n==8||n==9) {
            assert(now.size()==(n==8?75:3));
            bases.insert(bases.end(),now.begin(),now.end());
        }
    }
    assert(now.empty());
    for(int bound:{10,11,12}) {
        cout<<"maximum internal degree "<<bound<<"\n";
        for(int n:{8,9}) {
            masks[n]=pairs[n]=triples[n]=hits[n]=0;
            for(const auto& G:bases) if(int(G.size())==n) check(G,bound);
            cout<<n<<" masks "<<masks[n]<<" pairs "<<pairs[n]<<" triples "
                <<triples[n]<<" bases allowing triples "<<hits[n]<<"\n";
        }
        cout<<"triple prefixes by length";
        for(auto& c:cases) {cout<<" "<<c;c=0;}
        cout<<"\nordered pair prefixes";
        for(auto& c:visited) {cout<<" "<<c;c=0;}
        cout<<"\n";
    }
    cout<<"all restoration tests passed\n";
}
