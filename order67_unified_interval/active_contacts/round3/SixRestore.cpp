// C++17. Compile in active_contacts/round3 with assertions enabled.
// Reuse the saturated cap-seven enumeration in pure_neighbourhoods/five.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main unused_caps_main
#include "../../pure_neighbourhoods/five/Caps.cpp"
#undef main
#pragma GCC diagnostic pop
#include <bitset>

namespace {
using Open = bitset<1024>;
struct Pair {
    int i, j, cost;
    Open open;
};
int bases = 0, pair_count = 0, triple_count = 0, min_degree_sum = 200;
long long prefixes[5]{};

void restore(const Graph &g) {
    ++bases;
    M full = B(14)-1, high = 0;
    int deg = 0;
    for (int i=0; i<14; ++i) {
        assert(wt(g[i])<=7);
        deg += wt(g[i]);
        if (wt(g[i])==7) high |= B(i);
    }
    vector<M> mask, seven, six;
    vector<bool> ind(B(14));
    for (M s=0; s<=full; ++s) {
        ind[s] = !has_edge(g,s);
        if (tri(g,s)) continue;
        assert(wt(s)<=7);
        mask.push_back(s);
        if (wt(s)==7) seven.push_back(s);
        if (wt(s)==6) six.push_back(s);
    }
    assert(seven.size()<=256 && six.size()<=1024);
    int N = int(mask.size());
    vector<bitset<256>> open7(N);
    vector<Open> open6(N);
    for (int i=0; i<N; ++i) {
        for (size_t j=0; j<seven.size(); ++j)
            if (ind[mask[i]&seven[j]]) open7[i].set(j);
        for (size_t j=0; j<six.size(); ++j)
            if (ind[mask[i]&six[j]]) open6[i].set(j);
    }
    // Two private vertices with one common label. Both fit into a
    // triangle-free seven exactly when the two open sets intersect.
    vector<Pair> pairs;
    for (int i=0; i<N; ++i) for (int j=0; j<=i; ++j) {
        if (high & mask[i] & mask[j]) continue;
        if ((open7[i]&open7[j]).any()) continue;
        pairs.push_back({i,j,wt(mask[i])+wt(mask[j]),open6[i]&open6[j]});
    }
    pair_count += int(pairs.size());
    // For a same-label triple i>=j>=l, test all three pairs and each
    // triangle-free six. The occurrence test at v charges h-1 for h>=1.
    for (auto &p:pairs) for (auto &q:pairs) if (p.i==q.i && p.j>=q.j)
        for (auto &r:pairs) if (r.i==p.j && r.j==q.j) {
            bool ok = true;
            for (int v=0; v<14; ++v) {
                int h = 0;
                for (int j:{p.i,p.j,q.j}) h += (mask[j]>>v)&1;
                if (wt(g[v])+max(0,h-1)>7) ok = false;
            }
            if (ok && (p.open&q.open).none()) ++triple_count;
        }
    // Distinct labels. A triangle with one position in each pair must
    // have its third vertex in a common-neighbour mask of a possible edge.
    auto compatible = [&](const Pair &p,const Pair &q) {
        M cover = 0;
        for (int i:{p.i,p.j}) for (int j:{q.i,q.j}) {
            M both = mask[i]&mask[j];
            if (ind[both]) cover |= both;
        }
        Open tests = p.open&q.open;
        for (size_t j=0; j<six.size(); ++j)
            if (tests[j] && !(cover&six[j])) return false;
        return true;
    };
    sort(pairs.begin(),pairs.end(),[](const Pair &p,const Pair &q){return p.cost<q.cost;});
    int hits[14]{};
    auto update = [&](const Pair &p,int dir) {
        bool ok = true;
        for (int v=0; v<14; ++v) {
            if (B(v)&mask[p.i]&mask[p.j]) hits[v] += dir;
            if (wt(g[v])+hits[v]>7) ok = false;
        }
        return ok;
    };
    using Index = vector<int>;
    Index choices;
    for (int i=0; i<int(pairs.size()); ++i) choices.push_back(i);
    auto search = [&](auto &&self,const Index &ids,int left,int d)->void {
        ++prefixes[4-left];
        if (!left) {
            min_degree_sum = min(min_degree_sum,d);
            return;
        }
        for (int i:ids) {
            const auto &p = pairs[i];
            if (update(p,1)) {
                Index next;
                if (left>1) for (int j:ids)
                    if (i<=j
                        && compatible(p,pairs[j])) next.push_back(j);
                self(self,next,left-1,d+p.cost);
            }
            update(p,-1);
        }
    };
    search(search,choices,4,deg);
}

// Delete every subset of edges preserving the triangle-free cap.
// A newly permitted eight must include both endpoints of the deleted edge.
void subgraphs(Graph &g,const vector<pair<int,int>> &edges) {
    restore(g);
    vector<pair<int,int>> options;
    for (auto [i,j]:edges) {
        g[i] ^= B(j);
        g[j] ^= B(i);
        if (!tfbig(g,(B(14)-1)^B(i)^B(j),6,B(i)|B(j))) options.emplace_back(i,j);
        g[i] ^= B(j);
        g[j] ^= B(i);
    }
    while (!options.empty()) {
        auto [i,j] = options.back();
        options.pop_back();
        g[i] ^= B(j);
        g[j] ^= B(i);
        subgraphs(g,options);
        g[i] ^= B(j);
        g[j] ^= B(i);
    }
}
}

int main() {
    k=7;
    vector<Graph> curr(1);
    curr[0][0]=B(1);
    curr[0][1]=B(0);
    for (n=2; n<14; ++n) {
        bysize.assign(n+1,{});
        for (M s=0;s<B(n);++s) bysize[wt(s)].push_back(s);
        next_gen.clear();
        buckets.clear();
        for (auto &g:curr) extend(g);
        curr.swap(next_gen);
    }
    assert(curr.size()==48);
    for (auto &g:curr) {
        vector<pair<int,int>> edges;
        for (int i=0; i<14; ++i) EACH(j,g[i]&(B(i)-1)) edges.emplace_back(i,j);
        subgraphs(g,edges);
    }
    cout<<"bases "<<bases<<" pairs "<<pair_count<<" triples "<<triple_count<<" prefixes";
    for (auto v:prefixes) cout<<" "<<v;
    cout<<" minimum "<<min_degree_sum<<endl;
    assert(bases==215 && triple_count==0 && min_degree_sum==143);
}
