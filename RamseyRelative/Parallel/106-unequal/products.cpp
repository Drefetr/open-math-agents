// Exhaustion B. Forward products, increasing orbit representatives,
// and maximum-degree inclusion/exclusion with forced vertices.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
using Bits = unsigned __int128;
Bits closed[128];

int indexOf(Bits x) {
    return uint64_t(x) ? __builtin_ctzll(x) : 64+__builtin_ctzll(x>>64);
}

int cardinality(Bits x) {
    return __builtin_popcountll(x) + __builtin_popcountll(x>>64);
}

bool searchSet(Bits x, int needed) {
    while (needed > 0) {
        if (cardinality(x) < needed) return false;
        int maxDegree = -1, pick = -1;
        for (Bits todo = x; todo; todo &= todo-1) {
            int u = indexOf(todo);
            int degree = cardinality(x & closed[u])-1;
            if (degree < 2) {
                // A maximum set can include this isolate or leaf.
                x &= ~closed[u];
                --needed;
                pick = -1;
                break;
            }
            if (degree > maxDegree) { maxDegree = degree; pick = u; }
        }
        if (pick < 0) continue;
        if (cardinality(x) < 2*needed) {
            Bits left = x;
            int bound = 0;
            while (left) {
                int u = indexOf(left);
                left &= left-1;
                if (Bits hit = left & closed[u]) left ^= hit & -hit;
                ++bound;
            }
            if (bound < needed) return false;
        }
        if (searchSet(x & ~closed[pick], needed-1)) return true;
        x ^= Bits(1) << pick;
    }
    return true;
}

using Matrix = vector<vector<int>>;

bool possible(const Matrix& g, vector<int> pool, int need) {
    int m = int(pool.size());
    if (need <= 0) return true;
    if (m < need) return false;
    if (m > 128) {
        int pivot = pool.front();
        pool.erase(pool.begin());
        if (possible(g, pool, need)) return true;
        pool.erase(remove_if(pool.begin(), pool.end(),
                   [&](int v) { return g[v][pivot]; }), pool.end());
        return possible(g, pool, need-1);
    }
    for (int i = 0; i < m; ++i) {
        closed[i] = Bits(1) << i;
        for (int j = 0; j < m; ++j)
            if (g[pool[i]][pool[j]]) closed[i] |= Bits(1) << j;
    }
    return searchSet(~Bits(0) >> (128-m), need);
}

int main() {
    set<pair<int,int>> target = {{159,24}, {176,26}, {193,28}, {200,29},
                                 {210,30}, {220,31}};
    for (string line; getline(cin, line); ) {
        istringstream f(line);
        int n, cap, b, mult, carry;
        if (!(f >> n >> cap >> b >> mult >> carry)) abort();
        if (!target.erase({n,cap}) || b <= 0 || n%b) abort();
        const int layers = n/b;
        Matrix g(n, vector<int>(n)), table = g;
        vector<int> steps;
        for (int s; f >> s; ) {
            if (s <= 0 || s >= n) abort();
            steps.push_back(s);
        }
        if (!f.eof()) abort();
        for (int i = 0; i < n; ++i) {
            int p = 1;
            for (int e = 0; e < i/b; ++e) p = p*mult%b;
            for (int j = 0; j < n; ++j) {
                int layer = i/b+j/b;
                table[i][j] = (i%b + p*(j%b) + carry*(layer/layers))%b
                              + (layer%layers)*b;
            }
            for (int j : steps) g[i][table[i][j]] = 1;
        }
        for (int i = 0; i < n; ++i) {
            set<int> v(table[i].begin(), table[i].end());
            if (int(v.size()) != n || table[i][0] != i || g[i][i]) abort();
            if (count(g[i].begin(), g[i].end(), 1) != cap) abort();
            for (int j = 0; j < n; ++j) {
                if (g[i][j] != g[j][i]) abort();
                for (int h = 0; h < n; ++h) {
                    if (g[i][j] && g[i][h] && g[h][j]) abort();
                    if (g[table[i][h]][table[i][j]] != g[h][j]) abort();
                    if (table[table[i][j]][h] != table[i][table[j][h]]) abort();
                }
            }
        }
        int rounds = 0;
        for (int d = 1; d < n; ++d) if (!g[0][d]) {
            vector<int> pool;
            for (int i = n-1; i > 0; --i)
                if (i != d && !g[i][0] && !g[i][d]) pool.push_back(i);
            if (possible(g, pool, cap-1)) abort();
            for (int i = 0; i < n; ++i) g[i][table[i][d]] = g[table[i][d]][i] = 1;
            ++rounds;
        }
        cout << "B  order " << n << "  cap " << cap << "  orbits " << rounds << endl;
    }
    if (!target.empty()) abort();
}
