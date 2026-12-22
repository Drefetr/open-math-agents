// Input: privateBases.cpp output. The six- and five-vertex quad bounds and
// the two larger families at order seven use fortyTwo.cpp, via Private.py.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <map>
#include <utility>
#include <vector>
using namespace std;
using V = vector<int>;
int pc(int x) { return __builtin_popcount(x); }
int bit(int x) { return __builtin_ctz(x); }

struct Group {
    V masks, charge;
    explicit Group(const V& v) : masks(v) {
        int seen = 0;
        for (int x : v) {
            for (int b = seen & x; b; b &= b-1) charge.push_back(bit(b));
            seen |= x;
        }
    }
    int cost() const { return charge.size(); }
};

struct Base {
    int n, h, total = 0;
    V alpha, ind, room;
    vector<Group> groups[6];

    Base(const V& g, int h) : n(g.size()), h(h), alpha(1 << n) {
        for (int m = 1; m < (1 << n); ++m) {
            int t = m & (m-1);
            alpha[m] = max(alpha[t], 1 + alpha[t & ~g[bit(m)]]);
        }
        assert(alpha.back() <= h);
        for (int m = 0; m < (1 << n); ++m) if (alpha[m] == pc(m)) ind.push_back(m);
        for (int x : g) {
            assert(alpha[x] == pc(x));
            room.push_back(h - pc(x));
            total += room.back();
        }
    }

    // Nondecreasing masks, with repetitions. Every subset containing the new
    // group position is checked against its independent extensions in W.
    void patterns(int r) {
        int avail[32] = {(1 << n)-1};
        V path, remaining = room;
        for (int& k : remaining) ++k;
        auto visit = [&](auto&& self, int start) -> void {
            int k = path.size();
            if (k == r) {
                groups[r].emplace_back(path);
                return;
            }
            for (int i = start; i < int(ind.size()); ++i) {
                int x = ind[i];
                bool ok = true;
                for (int t = x; t; t &= t-1) if (!remaining[bit(t)]) { ok = false; break; }
                if (!ok) continue;
                for (int m = (1 << k)-1; m >= 0; --m) {
                    int y = avail[(1 << k)+m] = avail[m] & ~x;
                    if (alpha[y] + pc(m) > h) { ok = false; break; }
                }
                if (!ok) continue;
                for (int t = x; t; t &= t-1) --remaining[bit(t)];
                path.push_back(x);
                self(self, i);
                path.pop_back();
                for (int t = x; t; t &= t-1) ++remaining[bit(t)];
            }
        };
        visit(visit, 0);
        sort(groups[r].begin(), groups[r].end(),
             [](auto& x, auto& y) { return x.cost() < y.cost(); });
    }

    // Add every edge between group positions with disjoint masks. This
    // supergraph may decrease independence, so failure excludes every completion.
    bool compatible(const Group& a, const Group& b) const {
        int all = (1 << n)-1;
        int avoidA[32] = {all}, avoidB[32] = {all};
        int free[32] = {(1 << b.masks.size())-1};
        for (int j = 1; j <= free[0]; ++j)
            avoidB[j] = avoidB[j & (j-1)] & ~b.masks[bit(j)];
        for (int i = 1; i < (1 << a.masks.size()); ++i) {
            int x = a.masks[bit(i)];
            avoidA[i] = avoidA[i & (i-1)] & ~x;
            if (i & (i-1)) free[i] = free[i & (i-1)] & free[i & -i];
            else {
                free[i] = 0;
                for (int k = 0; k < int(b.masks.size()); ++k)
                    if (b.masks[k] & x) free[i] |= 1 << k;
            }
            for (int j = free[i]; j; j = (j-1) & free[i])
                if (pc(i) + pc(j) + alpha[avoidA[i] & avoidB[j]] > h+2) return false;
        }
        return true;
    }

    // Select a family of given sizes. Charge each W vertex separately.
    bool family(const V& shape) {
        vector<const Group*> picked;
        V reserve(shape.size()+1);
        for (int k = int(shape.size())-1; k >= 0; --k) {
            if (groups[shape[k]].empty()) return false;
            reserve[k] = reserve[k+1] + groups[shape[k]][0].cost();
        }
        auto search = [&](auto&& self, int k, int start, int left) -> bool {
            if (k == int(shape.size())) return true;
            auto& opts = groups[shape[k]];
            for (int i = start; i < int(opts.size()); ++i) {
                auto& x = opts[i];
                if (x.cost() + reserve[k+1] > left) break;
                bool ok = true;
                for (int v : x.charge) if (--room[v] < 0) ok = false;
                if (ok) for (auto y : picked) if (!compatible(x, *y)) { ok = false; break; }
                if (ok) {
                    picked.push_back(&x);
                    bool repeat = k+1 < int(shape.size()) && shape[k] == shape[k+1];
                    if (self(self, k+1, repeat ? i : 0, left - x.cost())) return true;
                    picked.pop_back();
                }
                for (int v : x.charge) ++room[v];
            }
            return false;
        };
        return search(search, 0, 0, total);
    }

    void check() {
        if (h == 5 || (h == 4 && n >= 12) || h == 2) {
            int budget = h == 5 ? 5 : h == 4 ? (n == 13 ? 0 : 8) : (n == 5 ? 0 : 4);
            assert(total <= budget);
            for (int r = 3; r <= min(5, h+1); ++r) {
                patterns(r);
                for (auto& g : groups[r]) assert(g.cost() >= r-2);
            }
        } else if (h == 4 && n == 11) {
            patterns(4);
            patterns(5);
            assert(!family({5,5}) && !family({5,4,4}) && !family({4,4,4,4}));
        } else if (h == 3 && n == 8) {
            patterns(3);
            patterns(4);
            assert(!family({4,4}) && !family({4,3}) && !family({3,3,3,3,3}));
        } else if (h == 3 && n == 7) {
            patterns(4);
            assert(!family({4,4,4}));
        } else assert(false);
    }
};

int main() {
    map<pair<int,int>,int> expected = {
        {{17,5},7}, {{13,4},1}, {{12,4},12}, {{11,4},105},
        {{8,3},3}, {{7,3},9}, {{5,2},1}
    };
    int n,h;
    while (cin >> n >> h) {
        V g(n);
        for (int& x : g) cin >> x;
        assert(cin);
        if (expected.count({n,h})) {
            --expected.at({n,h});
            Base(g,h).check();
        }
    }
    for (auto& item : expected) assert(item.second == 0);
    // At order four enumerate all labelled graphs, without isomorphism pruning.
    int count = 0;
    for (int m = 0; m < 64; ++m) {
        V g(4);
        int k = 0;
        for (int i = 0; i < 4; ++i) for (int j = 0; j < i; ++j)
            if ((m >> k++) & 1) g[i] |= 1 << j, g[j] |= 1 << i;
        bool ok = true;
        for (int i = 0; i < 4; ++i) for (int j = 0; j < i; ++j)
            for (int t = 0; t < j; ++t) {
                int e = ((g[i] >> j)&1) + ((g[i] >> t)&1) + ((g[j] >> t)&1);
                if (e == 0 || e == 3) ok = false;
            }
        if (ok) { ++count; Base(g,2).check(); }
    }
    assert(count == 18);
    cout << "Single-group charges and family tests passed on 138 bases and 18 labelled graphs.\n";
}
