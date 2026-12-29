// Exhaustion A. Use differences and branch on the last chosen point.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <vector>
using namespace std;

using Mask = unsigned __int128;
constexpr int limit = 220;
int diffTable[limit][limit];
bool edge[limit][limit];
Mask row[128];

void require(bool ok) {
    if (!ok) throw runtime_error("difference check failed");
}

int first(Mask x) {
    return uint64_t(x) ? __builtin_ctzll(x) : 64 + __builtin_ctzll(x >> 64);
}

bool large(Mask pool, int need) {
    if (__builtin_popcountll(pool) + __builtin_popcountll(pool >> 64) < need)
        return false;
    if (need <= 1) return true;
    // The first need-1 cliques alone cannot supply the set.
    int stack[128], size = 0, blocks = 0;
    Mask todo = pool;
    while (todo) {
        int x = first(todo);
        todo &= todo - 1;
        if (++blocks >= need) stack[size++] = x;
        if (Mask hit = todo & row[x]) {
            int y = first(hit);
            todo ^= Mask(1) << y;
            if (blocks >= need) stack[size++] = y;
        }
    }
    while (size) {
        int x = stack[--size];
        pool ^= Mask(1) << x;
        if (large(pool & ~row[x], need-1)) return true;
    }
    return false;
}

bool contains(vector<int> v, int need) {
    if (need <= 0) return true;
    if (int(v.size()) < need) return false;
    while (v.size() > 128) {
        int x = v.back();
        v.pop_back();
        vector<int> take;
        for (int y : v) if (!edge[x][y]) take.push_back(y);
        if (contains(take, need-1)) return true;
    }
    for (size_t i = 0; i < v.size(); ++i) {
        row[i] = 0;
        for (size_t j = 0; j < v.size(); ++j)
            if (edge[v[i]][v[j]]) row[i] |= Mask(1) << j;
    }
    return large(~Mask(0) >> (128-v.size()), need);
}

void check(int n, int cap, int b, int mult, int carry, const set<int>& steps) {
    require(1 < b && b <= n && n <= limit && n%b == 0 && cap > 1);
    int layers = n/b;
    for (int x = 0; x < n; ++x) {
        int p = 1, inv = 1;
        for (int e = 0; e < x/b; ++e) p = p*mult % b;
        while (inv < b && inv*p % b != 1) ++inv;
        require(inv < b);
        set<int> seen;
        for (int y = 0; y < n; ++y) {
            int col = (y-x-carry*(x/b > y/b))*inv;
            int d = (col%b+b)%b + b*((y/b-x/b+layers)%layers);
            diffTable[x][y] = d;
            seen.insert(d);
            edge[x][y] = steps.count(d);
        }
        require(int(seen.size()) == n && diffTable[x][x] == 0 && !edge[x][x]);
    }
    for (int x = 0; x < n; ++x) for (int y = 0; y < n; ++y) {
        require(edge[x][y] == edge[y][x]);
        for (int z = 0; z < n; ++z) {
            require(!(edge[x][y] && edge[y][z] && edge[z][x]));
            require(diffTable[diffTable[x][y]][diffTable[x][z]] == diffTable[y][z]);
        }
    }
    int rounds = 0;
    for (;;) {
        int d = 0, best = n;
        for (int i = 1; i < n; ++i) if (!edge[0][i]) {
            int count = 0;
            for (int x = 1; x < n; ++x)
                if (x != i && !edge[0][x] && !edge[i][x]) ++count;
            if (count < best) { best = count; d = i; }
        }
        if (!d) break;
        vector<int> pool;
        for (int x = 1; x < n; ++x)
            if (x != d && !edge[0][x] && !edge[d][x]) pool.push_back(x);
        require(!contains(pool, cap-1));
        // No target set uses this difference in either direction.
        for (int x = 0; x < n; ++x) for (int y = 0; y < n; ++y)
            if (diffTable[x][y] == d) edge[x][y] = edge[y][x] = true;
        ++rounds;
    }
    cout << "A  order " << n << "  cap " << cap << "  orbits " << rounds << endl;
}

int main() {
    string line;
    int count = 0;
    while (getline(cin, line)) {
        istringstream in(line);
        int n, cap, b, mult, carry;
        require(bool(in >> n >> cap >> b >> mult >> carry));
        set<int> steps;
        for (int s; in >> s;) require(0 < s && s < n && steps.insert(s).second);
        require(in.eof() && int(steps.size()) == cap);
        check(n, cap, b, mult, carry, steps);
        ++count;
    }
    require(count == 6);
}
