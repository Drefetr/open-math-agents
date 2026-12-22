// Generate every triangle-free base W up to isomorphism, from scratch.
// Output fields are order, independent-set bound, then one neighbourhood
// mask per vertex.  Bit i represents vertex i, with labels starting at zero.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <utility>
#include <vector>
using namespace std;
using V = vector<int>;
using Graphs = vector<V>;
int sizeOf(int m) { return __builtin_popcount(m); }

V independentSets(const V& g) {
    V sets{0};
    for (int i = 0; i < int(g.size()); ++i) {
        int before = sets.size();
        for (int j = 0; j < before; ++j)
            if (!(g[i] & sets[j])) sets.push_back(sets[j] | (1 << i));
    }
    return sets;
}

// Use this invariant only to avoid unnecessary isomorphism tests.
V signature(const V& g) {
    V result;
    for (int m : g) {
        V d;
        for (int i = 0; i < int(g.size()); ++i)
            if (m >> i & 1) d.push_back(sizeOf(g[i]));
        sort(d.begin(), d.end());
        int key = 0;
        for (int x : d) key = 8 * key + 1 + x;
        result.push_back(key);
    }
    sort(result.begin(), result.end());
    return result;
}

bool isomorphic(const V& a, const V& b) {
    int n = a.size();
    assert(n == int(b.size()));
    V image(n);
    auto visit = [&](auto&& self, int k, int used) -> bool {
        if (k == n) return true;
        for (int j = 0; j < n; ++j) {
            if ((used >> j & 1) || sizeOf(a[k]) != sizeOf(b[j])) continue;
            bool ok = true;
            for (int i = 0; i < k; ++i)
                if ((a[k] >> i & 1) != (b[j] >> image[i] & 1)) ok = false;
            if (!ok) continue;
            image[k] = j;
            if (self(self, k + 1, used | (1 << j))) return true;
        }
        return false;
    };
    return visit(visit, 0, 0);
}

// If alpha <= h, a root has at most h neighbours and its
// nonneighbours have alpha <= h-1. No external Ramsey input.
int orderLimit(int h) {
    return h ? 1 + h + orderLimit(h - 1) : 0;
}

const Graphs& generate(int n, int h) {
    static map<pair<int,int>, Graphs> cache;
    pair<int,int> key{n,h};
    if (cache.count(key)) return cache.at(key);
    Graphs& reps = cache[key];
    if (n > orderLimit(h)) return reps;
    if (n <= 1) {
        reps.emplace_back(n, 0);
        return reps;
    }
    map<V, Graphs> seen;
    auto save = [&](const V& g) {
        auto& candidates = seen[signature(g)];
        for (const V& old : candidates) if (isomorphic(g, old)) return;
        candidates.push_back(g);
        reps.push_back(g);
    };
    // Label root n-1. Its d neighbours occupy m through n-2.
    for (int d = 0; d <= min(h, n - 1); ++d) {
        int m = n - 1 - d;
        for (V g : generate(m, h - 1)) {
            V ind = independentSets(g), masks;
            for (int x : ind) if (sizeOf(x) >= d - 1) masks.push_back(x);
            g.resize(n);
            for (int i = m; i < n - 1; ++i) {
                g[i] = 1 << (n - 1);
                g[n - 1] |= 1 << i;
            }
            // Each independent set of nonneighbours extends by exactly
            // those neighbours whose masks avoid it.
            V count;
            for (int x : ind) count.push_back(sizeOf(x));
            vector<V> avoids;
            for (int x : masks) {
                V t;
                for (int i = 0; i < int(ind.size()); ++i)
                    if (!(x & ind[i])) t.push_back(i);
                avoids.push_back(t);
            }
            auto visit = [&](auto&& self, int k, int lo) -> void {
                int room = 0, deficit = 0, forced = 0, ban = 0;
                for (int i = 0; i < m; ++i) {
                    int t = sizeOf(g[i]);
                    if (t + d - k < d) return;
                    if (t == k) forced |= 1 << i;
                    if (t == h) ban |= 1 << i;
                    deficit += max(0, d - t);
                    room += h - t;
                }
                if (deficit > (d - k) * (h - 1)) return;
                if (room < (d - k) * (d - 1)) return;
                if (k == d) {
                    save(g);
                    return;
                }
                for (int z = lo; z < int(masks.size()); ++z) {
                    int x = masks[z];
                    if ((x & forced) != forced || (x & ban)) continue;
                    bool ok = true;
                    for (int i : avoids[z]) if (count[i] == h) { ok = false; break; }
                    if (!ok) continue;
                    for (int i : avoids[z]) ++count[i];
                    for (int i = 0; i < m; ++i) if (x >> i & 1) g[i] |= 1 << (m + k);
                    g[m + k] |= x;
                    self(self, k + 1, z);
                    g[m + k] ^= x;
                    for (int i = 0; i < m; ++i) if (x >> i & 1) g[i] ^= 1 << (m + k);
                    for (int i : avoids[z]) --count[i];
                }
            };
            visit(visit, 0, 0);
        }
    }
    return reps;
}

int main() {
    auto emit = [](int n, int h, int expected) {
        const Graphs& graphs = generate(n, h);
        assert(int(graphs.size()) == expected);
        cerr << n << ' ' << h << ' ' << graphs.size() << '\n';
        for (const V& g : graphs) {
            cout << n << ' ' << h;
            for (int i = 0; i < n; ++i) {
                assert(!(g[i] >> i & 1));
                for (int j = 0; j < i; ++j) {
                    assert((g[i] >> j & 1) == (g[j] >> i & 1));
                    if (g[i] >> j & 1) assert(!(g[i] & g[j]));
                }
                cout << ' ' << g[i];
            }
            for (int m : independentSets(g)) assert(sizeOf(m) <= h);
            cout << '\n';
        }
    };
    emit(18, 5, 0);
    emit(17, 5, 7);
    emit(16, 5, 2576);
    emit(14, 4, 0);
    emit(13, 4, 1);
    emit(12, 4, 12);
    emit(11, 4, 105);
    emit(10, 4, 313);
    emit(9, 3, 0);
    emit(8, 3, 3);
    emit(7, 3, 9);
    emit(6, 3, 15);
    emit(5, 3, 9);
    emit(6, 2, 0);
    emit(5, 2, 1);
}
