// Exact private group tests for six and seven exterior labels.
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
using Bits = bitset<1024>;
struct Pair { M x, y; int cost; };
long long bases, pair_count, visits[9];
int target;

void check(const Graph& g) {
    const int size = n + 1;
    ++bases;
    vector<M> masks, top, next;
    for (M x = 0; x < B(size); ++x) {
        if (tri(g, x)) continue;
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
    if (size == 12) { assert(pairs.empty()); return; }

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
    auto index = [&](M x) { return lower_bound(masks.begin(), masks.end(), x) - masks.begin(); };
    for (Pair a : pairs) for (Pair b : pairs) {
        if (a.x != b.x || a.y > b.y || (a.y & b.y & full)) continue;
        if ((miss[index(a.y)] & miss[index(b.y)]).any()) continue;
        // A common open (k-1)-set excludes this private triple.
        assert((open[a.x] & open[a.y] & open[b.y]).any());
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
    search(search, target, capacity, rows);
}

// Visit every subgraph retaining the triangle-free cap, in deletion order.
void subgraphs(Graph& g, const vector<pair<int,int>>& live) {
    check(g);
    vector<pair<int,int>> options;
    for (auto [u, v] : live) {
        g[u] ^= B(v); g[v] ^= B(u);
        if (!tfbig(g, (B(n+1)-1) ^ B(u) ^ B(v), k-1, B(u) | B(v)))
            options.emplace_back(u, v);
        g[u] ^= B(v); g[v] ^= B(u);
    }
    while (!options.empty()) {
        auto [u, v] = options.back();
        options.pop_back();
        g[u] ^= B(v); g[v] ^= B(u);
        subgraphs(g, options);
        g[u] ^= B(v); g[v] ^= B(u);
    }
}

void run(int cap, int order, int groups, int expected) {
    k = cap;
    target = groups;
    pair_count = bases = 0;
    fill(begin(visits), end(visits), 0);
    vector<Graph> curr(1);
    curr[0][0] = B(1); curr[0][1] = B(0);
    for (n = 2; n < order; ++n) {
        bysize.assign(n+1, {});
        for (M s = 0; s < B(n); ++s) bysize[wt(s)].push_back(s);
        next_gen.clear(); buckets.clear();
        for (auto& g : curr) extend(g);
        if (n == order-1) {
            for (auto& g : next_gen) {
                vector<pair<int,int>> edges;
                for (int i = 0; i <= n; ++i)
                    EACH(j, g[i] & (B(i)-1)) edges.emplace_back(i, j);
                subgraphs(g, edges);
            }
        }
        curr.swap(next_gen);
    }
    assert(bases == expected);
    cout << "cap " << k << " order " << order << " saturated " << curr.size()
         << " bases " << bases << " pairs " << pair_count;
    if (target > 1) {
        cout << " visits";
        for (int i = target; i >= 0; --i) cout << " " << visits[i];
    }
    cout << endl;
}
}
int main() {
    run(6, 12, 1, 64);
    run(6, 11, 6, 1961);
    run(7, 14, 4, 215);
}
