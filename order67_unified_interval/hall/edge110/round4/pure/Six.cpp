// Pure case with one internal bare edge. C++17, assertions required.
// See Six.md. Paths in this file start in hall/edge110/round4/pure/.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main unused_caps_main
#include "../../../../pure_neighbourhoods/five/Caps.cpp"
#undef main
#pragma GCC diagnostic pop
#include <bitset>

// First stage of active_contacts/round3/TwoBare.cpp, through the single rows.
namespace {
const M base=B(13)-1;
long long singles, candidates;
struct Candidate { int mate; M mask; Graph upper; };
vector<Candidate> rows;

// The new vertex 13 has prescribed core mask S. The bare edge to x
// is omitted from this graph, as all cap tests use at most one of them.
void carveMask(Graph h,int x,M S) {
    EACH(u,S) EACH(v,h[u]&S) if (h[v]&h[u]&S) {
        int a[]={(int)u,(int)v,ix(h[v]&h[u]&S),(int)u};
        for(int i=0;i<3;++i) {
            int j=a[i],l=a[i+1];
            M pair=B(j)|B(l);
            h[j]^=B(l); h[l]^=B(j);
            // A newly triangle-free eight must contain both endpoints.
            // Test first without 13, then with 13 and without its mate.
            if (!tfbig(h,base^pair,6,pair) &&
                !tfbig(h,base^pair^B(x),5,pair|B(13)))
                carveMask(h,x,S);
            h[j]^=B(l); h[l]^=B(j);
        }
        return;
    }
    rows.push_back({x,S,h});
}

void examine(const Graph &g) {
    rows.clear();
    vector<M> seven;
    for(M s=1;s<=base;++s)
        if(wt(s)==7 && !tri(g,s)) seven.push_back(s);
    for(int x=0;x<13;++x) {
        for(M S=0;S<=base;++S) if(wt(S)<=6 && !(S&B(x))) {
            bool good=true;
            for(M q:seven) if(!(B(x)&q) && !has_edge(g,q&S)) {
                good=false;
                break;
            }
            if(!good) continue;
            Graph h=g;
            h[x]&=~S;
            EACH(v,g[x]&S) h[v]&=~B(x);
            if(tfbig(h,base^B(x),7,B(x))) continue;
            ++singles;
            h[13]=S;
            EACH(v,S) h[v]|=B(13);
            carveMask(h,x,S);
        }
    }
    candidates+=rows.size();

}
}

namespace {
constexpr int V=14, L=1<<V;
constexpr M all=L-1;
bool good[L], ind[L];
long long bases, totalPairs;
long long hits[6]{};

// Use the extra vertex 14 to mark the unique bare edge. The explicit
// isomorphism test fixes vertex 14, preserving that edge setwise.
bool firstVisit(Graph g, int x){
    assert(n==14);
    g[V]=B(13)|B(x);
    g[13]|=B(V);
    g[x]|=B(V);
    Labels key{};
    auto &vec=buckets[partition(g,key)];
    for(int index:vec){
        const auto &h=next_gen[index];
        Labels other{};
        partition(h,other);
        Graph avail{};
        for(int i=0;i<V;i++)for(int j=0;j<V;j++)
            if(key[i]==other[j])avail[i]|=B(j);
        avail[V]=B(V);
        if(iso(g,h,avail,B(V+1)-1))return false;
    }
    vec.push_back(next_gen.size());
    next_gen.push_back(g);
    return true;
}

// At each graph test every non-bare edge deletion against both projections.
// Keep recursing even through graphs with degrees too large. Only the
// restoration step is restricted to maximum degree seven.
void reduce(Graph &g, int x){
    if(!firstVisit(g,x))return;
    M edge=B(x)|B(13);
    for(int i=0;i<V;++i)EACH(j,g[i]&(B(i)-1)){
        M p=B(i)|B(j);
        if(p==edge)continue;
        g[i]^=B(j);
        g[j]^=B(i);
        bool ok=true;
        for(int a:{x,13})if(!(p&B(a))&&tfbig(g,all^B(a)^p,6,p))ok=false;
        if(ok)reduce(g,x);
        g[i]^=B(j);
        g[j]^=B(i);
    }
}

struct Duo {M x,y; int cost;};

bool testPairs(const Graph &g, int sum, const vector<Duo> &raw){
    // Sort by cost for pruning a five-pair multiset search.
    auto pairs=raw;
    sort(pairs.begin(),pairs.end(),[](Duo a,Duo b){return a.cost<b.cost;});
    if(pairs.empty() || sum+5*pairs[0].cost>134)return 0;
    int H[14]{},D[14]{};
    for(int u=0;u<V;++u) D[u]=wt(g[u]);
    while(!pairs.empty() && pairs.back().cost+4*pairs[0].cost+sum>134)pairs.pop_back();
    // A commonly open six must meet a possible cross-edge intersection.
    int len=pairs.size();
    vector<M>six;
    for(M s=1;s<=all;++s)if(good[s]&&wt(s)==6)six.push_back(s);
    vector<vector<int>> candidate;
    for(auto p:pairs){
        vector<int> valid;
        int j=0;
        for(auto q:pairs){
            if(p.cost+q.cost+sum+3*pairs[0].cost>134)break;
            M cover=0;
            for(auto i:{p.x,p.y})for(auto j:{q.x,q.y})if(ind[i&j])cover|=i&j;
            bool ok=true;
            for(M s:six)if(!(s&cover)&&ind[s&p.x]&&ind[s&p.y]&&ind[s&q.x]&&ind[s&q.y]){
                ok=false;break;
            }
            if(ok)valid.push_back(j);
            ++j;
        }
        candidate.push_back(valid);
    }
    // H counts duplicated uses of a base vertex within the chosen pairs.
    // D records partial internal degrees on the base.
    bool found=false;
    auto visit=[&](auto &&self,int taken,int cost,const vector<int> &idx)->void{
        if(found)return;
        ++hits[taken];
        if(taken==5){found=true;return;}
        for(int z:idx){
            Duo p=pairs[z];
            if(cost+(5-taken)*p.cost>134)break;
            bool ok=true;
            EACH(u,p.x&p.y)if(++H[u]+wt(g[u])>7)ok=false;
            EACH(u,p.x)if(++D[u]>12)ok=false;
            EACH(u,p.y)if(++D[u]>12)ok=false;
            if(ok){
                int lo=0;
                for(int u=0;u<V;++u)lo+=max(D[u],8+!!(g[V]&B(u)));
                if(lo>134)ok=false;
            }
            if(ok){
                vector<int> next;
                if(taken<4)set_intersection(lower_bound(idx.begin(),idx.end(),z),idx.end(),candidate[z].begin(),candidate[z].end(),back_inserter(next));
                self(self,taken+1,cost+p.cost,next);
            }
            EACH(u,p.x&p.y)--H[u];
            EACH(u,p.x)--D[u];
            EACH(u,p.y)--D[u];
        }
    };
    vector<int> idx;
    for (int i=0;i<len;++i)idx.push_back(i);
    visit(visit,0,sum,idx);
    return found;
}
void probe(Graph g) {
    M edge=g[V],hi=0;
    int sum=0;
    for(int v=0;v<V;++v) {
        g[v]&=all;
        if(wt(g[v])>7)return;
        if(wt(g[v])==7)hi|=B(v);
        sum+=wt(g[v]);
    }
    ++bases;
    vector<M>seven,masks;
    ind[0]=good[0]=1;
    for(int s=1;s<L;++s){
        int q=s&(s-1),u=ix(s);
        ind[s]=ind[q]&&!(g[u]&q);
        good[s]=good[q]&&ind[g[u]&q]&&(s&edge)!=edge;
        if(!good[s])continue;
        assert(wt(s)<=7);
        if(wt(s)==7)seven.push_back(s);
        if(!ind[s])masks.push_back(s);
    }

    // remain[s] consists of the safe sevens open to mask s.
    constexpr int MD=512;
    using Test=bitset<MD>;
    static Test remain[L];
    assert(seven.size()<=MD);
    Test universe;
    Test vertex[V]{};
    for(int i=0;i<(int)seven.size();++i){
       universe.set(i);
       EACH(u,seven[i])vertex[u].set(i);
    }
    remain[0]=universe;
    for(M s:masks){
        int v=ix(s);M q=s&(s-1);
        Test hit;
        EACH(u,g[v]&q)hit|=vertex[u];
        remain[s]=(ind[q]?universe:remain[q])&~(vertex[v]&hit);
    }
    vector<M> ma,sub;
    for(M s:masks){
        bool maximal=true;
        EACH(z,all^s)if(good[s|B(z)]){maximal=false;break;}
        if(maximal)ma.push_back(s);
    }
    // Maximal masks test possible partners before enumerating all pairs.
    vector<M>valid;
    for(M s:ma){
       assert(remain[s].any());
       for(M r:ma)if((remain[s]&remain[r]).none()){valid.push_back(s);break;}
    }
    if(valid.empty())return;
    for(M s:masks)for(M r:valid)if((remain[s]&remain[r]).none()){sub.push_back(s);break;}
    vector<Duo> pairs;

    for(M s:sub)for(M r:sub){
        if(r>s)break;
        if((r&s&hi)||(remain[s]&remain[r]).any())continue;
        pairs.push_back({s,r,wt(s)+wt(r)});
    }
    totalPairs+=pairs.size();
    assert(!testPairs(g,sum,pairs));
}
}
int main(){
    k=7;
    vector<Graph> curr(1);
    curr[0][0]=B(1);
    curr[0][1]=B(0);
    for(n=2;n<13;++n) {
        bysize.assign(n+1,{});
        for(M s=0;s<B(n);++s) bysize[wt(s)].push_back(s);
        next_gen.clear();
        buckets.clear();
        for(auto &g:curr) extend(g);
        curr.swap(next_gen);
    }
    n=14;
    next_gen.clear();buckets.clear();
    for(auto &g:curr){
        examine(g);
        for(auto p:rows){
            p.upper[13]|=B(p.mate);
            p.upper[p.mate]|=B(13);
            reduce(p.upper,p.mate);
        }
    }
    assert(curr.size()==1316 && singles==317484 && candidates==16304);
    cout<<"cores "<<curr.size()<<" single rows "<<candidates
        <<" graph classes "<<next_gen.size()<<endl;
    for(auto &g:next_gen)probe(g);
    cout<<"bases "<<bases<<" pairs "<<totalPairs<<" prefixes";
    for(long long count:hits)cout<<" "<<count;
    cout<<endl;
    assert(!hits[5]);
}
