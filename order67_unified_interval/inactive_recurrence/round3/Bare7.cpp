// Seven exterior labels with one internal bare edge among the missed vertices.
// Reuse the saturated K4-free graph generator documented in Caps.md.
#include <bitset>
#include <numeric>
#include <tuple>
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main unused_caps_program
#include "../../pure_neighbourhoods/five/Caps.cpp"
#undef main
#pragma GCC diagnostic pop

namespace {
// Delete one endpoint of the unique bare edge, saturate the remaining
// graph, then reverse that construction. Vertex n is the restored endpoint.
long long roots=0,leaves=0,partial=0;
M bare;
struct Rec{Graph g;M fixed;};
unordered_map<uint64_t,vector<Rec>> seen;

// Isomorphism must preserve the bare edge setwise. Keep the first copy.
bool uniqueBase(const Graph& g) {
    Labels a{};
    uint64_t h=partition(g,a);
    auto& bucket=seen[h];
    for(auto& saved:bucket){
        Labels b{};
        partition(saved.g,b);
        Graph can{};
        for(int i=0;i<=n;i++)for(int j=0;j<=n;j++)
            if(a[i]==b[j]&&bool(bare&B(i))==bool(saved.fixed&B(j)))can[i]|=B(j);
        if(iso(g,saved.g,can,B(n+1)-1))return false;
    }
    bucket.push_back({g,bare});
    return true;
}
void uniqueCheck(const Graph&g);
bool bad(const Graph&g){
    // For a new unsafe base there must be a (k+1)-set avoiding one end.
    EACH(i,bare) if(tfbig(g,(B(n+1)-1)^B(i),k+1,0))return true;
    return false;
}
void weakenBare(Graph&g){
    if(!uniqueBase(g))return;
    ++leaves;
    uniqueCheck(g);
    for(int i=0;i<=n;i++)EACH(j,g[i]&(B(i)-1)){
        if((B(i)|B(j))==bare)continue;
        g[i]^=B(j);g[j]^=B(i);
        bool ok=true;
        EACH(a,bare)if(!((B(i)|B(j))&B(a))){
            if(tfbig(g,(B(n+1)-1)^B(i)^B(j)^B(a),k-1,B(i)|B(j)))ok=false;
        }
        if(ok)weakenBare(g);
        g[i]^=B(j);g[j]^=B(i);
    }
}
void split(Graph& g,M x){
    if(bad(g))return;
    ++partial;
    EACH(i,x)EACH(j,x&g[i])if(M r=x&g[i]&g[j]){
        int z[3]={int(i),int(j),ix(r)};
        for(int a=0;a<3;a++){
            int u=z[a],v=z[(a+1)%3];
            g[u]^=B(v);g[v]^=B(u);
            split(g,x);
            g[u]^=B(v);g[v]^=B(u);
        }
        return;
    }
    ++roots;
    weakenBare(g);
}
void extendBare(const Graph& parent){
    for(int a=0;a<n;a++){
        bare=B(n)|B(a);
        M all=(B(n)-1)^B(a);
        for(M x=all;;x=(x-1)&all){
            if(wt(x)<=k-1&&wt(x)<=wt(parent[a]&~x)){
                Graph g=parent;
                g[n]=x|B(a);g[a]=(parent[a]&~x)|B(n);
                EACH(i,x)g[i]=(parent[i]&~B(a))|B(n);
                split(g,x);
            }
            if(!x)break;
        }
    }
}
void generate(int cap,int size) {
    k=cap;
    vector<Graph> curr(1);
    curr[0][0]=B(1);curr[0][1]=B(0);
    for(n=2;n<size-1;n++){
        bysize.assign(n+1,{});
        for(M x=0;x<B(n);x++)bysize[wt(x)].push_back(x);
        next_gen.clear();buckets.clear();
        for(auto&g:curr)extend(g);
        curr.swap(next_gen);
    }
    for(auto&g:curr)extendBare(g);
    cout<<"Cap "<<k<<" order "<<size<<" parents "<<curr.size()<<" partial "<<partial
        <<" roots "<<roots<<" bases "<<leaves<<endl;
}

using Bits = bitset<1024>;
struct Pair { M x, y; int cost; };
long long bases, pair_count, visits[9];
int target = 7; M bare2 = 0; long long extended = 0; long long triples=0, quadruples=0;

void test(const Graph& g) {
    const int size = n + 1;
    ++bases;
    vector<M> masks, top, next;
    for (M x = 0; x < B(size); ++x) {
        if ((bare & x) == bare || (bare2 && (bare2 & x)==bare2) || tri(g, x)) continue;
        masks.push_back(x);
        if (wt(x) == k) top.push_back(x);
        if (wt(x) == k - 1) next.push_back(x);
    }
    assert(top.size() <= 256 && next.size() <= 1024);

    // At a vertex of degree k one cannot see both members of a pair.
    M full = 0;
    int capacity = 8 * size + 30;
    int deg[16]{}, hits[16]{};
    for (int i = 0; i < size; ++i) {
        hits[i] = deg[i] = wt(g[i]);
        if (deg[i] == k) full |= B(i);
        capacity -= deg[i];
    }
    vector<bitset<256>> miss(masks.size());
    vector<Pair> pairs;
    for (size_t i = 0; i < masks.size(); ++i) {
        M x = masks[i];
        for (size_t j = 0; j < top.size(); ++j)
            if (!has_edge(g, x & top[j])) miss[i].set(j);
        for (size_t j = 0; j <= i; ++j) {
            M y = masks[j];
            if ((x & y & full) || (miss[i] & miss[j]).any()) continue;
            pairs.push_back({y, x, wt(x) + wt(y)});
        }
    }
    pair_count += pairs.size();


    // Only masks participating in pairs can occur in a triple.
    vector<M> endpoints;
    for (Pair a : pairs) { endpoints.push_back(a.x); endpoints.push_back(a.y); }
    sort(endpoints.begin(), endpoints.end());
    endpoints.erase(unique(endpoints.begin(), endpoints.end()), endpoints.end());
    vector<Bits> open(B(size));
    Bits containing[16];
    for (size_t j = 0; j < next.size(); ++j) {
        EACH(i, next[j]) containing[i].set(j);
        for (M x : endpoints)
            if (!has_edge(g, x & next[j])) open[x].set(j);
    }
    vector<array<M,3>> triads;
    auto index = [&](M x) { return lower_bound(masks.begin(), masks.end(), x) - masks.begin(); };
    for (Pair a : pairs) for (Pair b : pairs) {
        if (a.x != b.x || a.y > b.y || (a.y & b.y & full)) continue;
        if ((miss[index(a.y)] & miss[index(b.y)]).any()) continue;
        // A common open (k-1)-set excludes this private triple.
        if ((open[a.x] & open[a.y] & open[b.y]).none()) {
            ++triples;
            triads.push_back({a.x, a.y, b.y});
        }
    }
    for (auto a : triads) for (auto b : triads) {
        if (a[0] != b[0] || a[1] != b[1] || a[2] > b[2]) continue;
        M x = a[2], y = b[2];
        if ((x & y & full) || (miss[index(x)] & miss[index(y)]).any()) continue;
        if ((open[a[0]] & open[x] & open[y]).any() || (open[a[1]] & open[x] & open[y]).any()) continue;
        bool ok = true;
        for (M w : masks) if (wt(w)==k-2 && !has_edge(g, w & a[0]) && !has_edge(g,w & a[1])
                              && !has_edge(g,w & x) && !has_edge(g,w & y)) { ok=false;break; }
        if (ok) ++quadruples;
    }
    auto compatible = [&](Pair a, Pair b) {
        M cover = 0;
        for (M x : {a.x, a.y}) for (M y : {b.x, b.y})
            if (!has_edge(g, x & y)) cover |= x & y;
        Bits common = open[a.x] & open[a.y] & open[b.x] & open[b.y];
        EACH(i, cover) common &= ~containing[i];
        return common.none();
    };
    sort(pairs.begin(), pairs.end(), [](Pair a, Pair b) {
        return tie(a.cost, a.x, a.y) < tie(b.cost, b.x, b.y);
    });
    auto change = [&](Pair a, int sign) {
        bool ok = true;
        EACH(i, a.x | a.y) {
            int both = bool(a.x & a.y & B(i));
            deg[i] += sign * (1 + both);
            hits[i] += sign * both;
            if (deg[i] > 12 || hits[i] > k) ok = false;
        }
        return ok;
    };
    auto search = [&](auto&& self, int left, int room, const vector<int>& rows) -> void {
        ++visits[left];
        assert(left > 0);
        for (int i : rows) {
            Pair a = pairs[i];
            if (left * a.cost > room) break;
            if (change(a, 1)) {
                vector<int> candidates;
                for (int j : rows) {
                    if (j < i) continue; // repetitions are allowed
                    if ((left - 1) * pairs[j].cost > room - a.cost) break;
                    if (compatible(a, pairs[j])) candidates.push_back(j);
                }
                self(self, left - 1, room - a.cost, candidates);
            }
            change(a, -1);
        }
    };
    vector<int> rows(pairs.size());
    iota(rows.begin(), rows.end(), 0);
    auto add3 = [&](array<M,3> a, int sign) {
        bool ok = true;
        EACH(i, a[0] | a[1] | a[2]) {
            int count = 0;
            for (M x : a) count += bool(x & B(i));
            deg[i] += sign * count;
            hits[i] += sign * (count-1);
            if (deg[i] > 12 || hits[i] > k) ok=false;
        }
        return ok;
    };
    // A triple supplies two units of group excess, a pair one.
    // We allow different triples with no compatibility check between
    // them, but require each ordinary pair to fit every two-subset.
    auto combination = [&](auto&& self, int start, int left, int room, const vector<int>& list) -> void {
        search(search, left, room, list);
        if (left < 2) return;
        for (int i=start; i<int(triads.size()); ++i) {
            auto a = triads[i];
            if (add3(a,1)) {
                vector<int> eligible;
                for (int j : list) {
                    bool ok = true;
                    for (int h=0; h<3; ++h)
                        if (!compatible({a[h],a[(h+1)%3],0},pairs[j])) ok=false;
                    if (ok) eligible.push_back(j);
                }
                int fee = wt(a[0])+wt(a[1])+wt(a[2]);
                self(self,i,left-2,room-fee,eligible);
            }
            add3(a,-1);
        }
    };
    combination(combination,0,target,capacity,rows);
}

void uniqueCheck(const Graph& g){
    test(g);
    // Add one endpoint of a second bare edge. All safe sixes of the
    // parent must contain its bare mate or an edge in its neighbourhood.
    int r=n+1;
    vector<M> top;
    for(M x=0;x<B(r);x++)if(wt(x)==k && (x&bare)!=bare && !tri(g,x))top.push_back(x);
    for(M x=0;x<B(r);x++)if(wt(x)<=6 && (x&bare)!=bare && !tri(g,x)){
        M isolated=x;
        EACH(i,x){
            if(wt(g[i])>=6){isolated=0;break;}
            isolated &= ~g[i];
        }
        if(!isolated)continue;
        for(M t:top)if(!has_edge(g,t&x)){
            isolated &= t;
            if(!isolated)break;
        }
        EACH(i,isolated){
            ++extended;
            Graph a=g;
            a[r]=x;
            EACH(j,x)a[j]|=B(r);
            bare2=B(i)|B(r);
            ++n;
            int saved=target;
            target=6;
            test(a);
            target=saved;
            --n;
            bare2=0;
        }
    }
}
}
int main() {
    for (int size : {12, 11}) {
        roots = leaves = partial = extended = 0;
        seen.clear();
        bases = pair_count = triples = quadruples = 0;
        fill(begin(visits), end(visits), 0);
        target = size == 12 ? 2 : 7;
        generate(6, size);
        assert(leaves == (size == 12 ? 8 : 8899));
        assert(extended == (size == 12 ? 0 : 4916));
        assert(bases == leaves + extended);
        cout << "with a second bare edge at order " << size+1 << " visits " << extended << endl;
        assert(!quadruples && !visits[0]);
        if (size == 12) assert(!triples);
        cout << "quadruples " << quadruples << " triples " << triples
             << " pairs " << pair_count << " visits";
        for (int i = target; i >= 0; --i) cout << " " << visits[i];
        cout << endl;
    }
}
