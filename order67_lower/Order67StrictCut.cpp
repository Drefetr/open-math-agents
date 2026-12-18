// Crossing-edge extension for a critical graph of maximum degree thirteen.
// The two shores each contain at least two vertices of positive degree.
// Run through Order67StrictCut.py, or compile with g++ -std=c++17 -O3.
#ifdef NDEBUG
#error This checker requires assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
constexpr int N = 16;
int P, n, m, A[N], B[N], row[N], col[N], indexv[N][N], adj[N];
long long total, filtered, trial;
int pop(int x) { return __builtin_popcount(x); }
struct Pair {
  int x, y, side, common;
};
vector<Pair> pairs;
// Give every relevant internal edge its own colour bit. For each
// conflict, M gives the bit for the third edge of the triangle.
bool exact() {
  int count = 0, mask = 0, M[N][N] = {};
  for (int j = 0; j < 2; j++)
    for (auto [x, y, s, w] : pairs)
      if (s == j && ((s ? B : A)[x] >> y & 1)) {
        assert(count < 28);
        int i = 1 << count++;
        if (s == 1)
          mask |= i;
        for (int z = 0; z < N; z++)
          if (w >> z & 1) {
            int a = s ? indexv[z][x] : indexv[x][z],
                b = s ? indexv[z][y] : indexv[y][z];
            M[a][b] = M[b][a] = i;
          }
      }
  int full = (1 << count) - 1;
  for (int i = 0; i < P; i++)
    for (int j = 0; j < P; j++)
      assert(bool(M[i][j]) == bool(adj[i] >> j & 1));
  assert(P <= 11);
  int demands[1 << 10][2], used = 0;
  // Complement all crossing colours to fix the last one as zero.
  int need = 1 << count;
  for (int X = 0; X < (1 << (P - 1)); X++) {
    int req[2] = {0, 0};
    for (int i = 0; i < P; i++) {
      int z = (X >> i) & 1;
      int t = adj[i] & (z ? X : ~X) & ((1 << i) - 1);
      while (t) {
        int j = __builtin_ctz(t);
        t &= t - 1;
        req[1 - z] |= M[i][j];
      }
    }
    if (req[0] & req[1])
      continue;
    int fixed = req[0] | req[1];
    // At most one requirement per shore is always achievable by flips.
    if (pop(fixed & mask) <= 1 && pop(fixed & ~mask) <= 1)
      return true;
    demands[used][0] = req[0];
    demands[used++][1] = req[1];
  }
  vector<bool> seen(1 << count);
  for (int i = 0; i < used; i++) {
    int *req = demands[i];
    // Otherwise mark all compatible internal colourings, including
    // independent flips of the shores. An early return needs full coverage.
    int free = full ^ req[0] ^ req[1];
    for (int d = free;; d = (d - 1) & free) {
      int z = d | req[1];
      for (int t : {0, mask, full, mask ^ full})
        if (!seen[z ^ t]) {
          seen[z ^ t] = true;
          if (!--need)
            return true;
        }
      if (!d)
        break;
    }
  }
  return false;
}
void checker() {
  for (int i = 0; i < P; i++)
    if (pop(adj[i]) < 2)
      return;
  trial++;
  assert(exact());
}
// Branch on the relevant internal edges. Suppress inclusions creating
// a K4 with three vertices on one shore or two vertices on each shore.
void edge(int i) {
  if (i == int(pairs.size())) {
    checker();
    return;
  }
  auto [x, y, side, common] = pairs[i];
  int *G = side ? B : A;
  int *H = side ? A : B;
  int *L = side ? row : col;
  bool ok = true;
  for (int j = 0; j < (side ? n : m); j++)
    if (common >> j & 1) {
      if ((L[j] & G[x] & G[y]) || (H[j] & common))
        ok = false;
    }
  auto flip = [&]() {
    G[x] ^= 1 << y;
    G[y] ^= 1 << x;
    for (int j = 0; j < (side ? n : m); j++)
      if (common >> j & 1) {
        int a = side ? indexv[j][x] : indexv[x][j];
        int b = side ? indexv[j][y] : indexv[y][j];
        adj[a] ^= 1 << b;
        adj[b] ^= 1 << a;
      }
  };
  if (ok) {
    flip();
    edge(i + 1);
    flip();
  }
  edge(i + 1);
}
// Crossing incidence matrix, with nonempty columns sorted by bitmask
// and rows sorted by nonincreasing degree. Only connected cases remain.
void pattern() {
  total++;
  if (row[n - 1] == 0)
    return;
  for (int i = 1; i < n; i++)
    if (pop(row[i - 1]) < pop(row[i]))
      return;
  int k = 0, reach = 1;
  for (int z = 0; z < n; z++)
    for (int i = 0; i < n; i++)
      if (reach >> i & 1)
        for (int j = 0; j < n; j++)
          if (row[i] & row[j])
            reach |= 1 << j;
  if (reach + 1 != (1 << n))
    return;
  for (int i = 0; i < n; i++)
    for (int j = 0; j < m; j++)
      if (row[i] >> j & 1) {
        if (pop(row[i]) + pop(col[j]) < 4)
          return;
        indexv[i][j] = k++;
      }
  assert(k == P);
  filtered++;
  pairs.clear();
  for (int i = 0; i < n; i++)
    for (int j = 0; j < i; j++)
      if (row[i] & row[j])
        pairs.push_back({i, j, 0, row[i] & row[j]});
  for (int i = 0; i < m; i++)
    for (int j = 0; j < i; j++)
      if (col[i] & col[j])
        pairs.push_back({i, j, 1, col[i] & col[j]});
  edge(0);
}
// Enumerate the sorted sequence of column masks, allowing repeats.
void choose(int j, int prev, int rest) {
  if (j == m) {
    if (!rest)
      pattern();
    return;
  }
  int mx = P == 11 ? 5 : (P + 5) / 2;
  for (int z = prev; z < (1 << n); z++) {
    if (pop(z) > mx || pop(z) > rest - (m - j - 1))
      continue;
    bool ok = true;
    for (int i = 0; i < n; i++)
      if (z >> i & 1) {
        if (pop(row[i]) == mx)
          ok = false;
        row[i] |= 1 << j;
      }
    col[j] = z;
    if (ok)
      choose(j + 1, z, rest - pop(z));
    for (int i = 0; i < n; i++)
      if (z >> i & 1)
        row[i] ^= 1 << j;
  }
}
int main() {
  for (P = 8; P <= 11; P++) {
    total = filtered = trial = 0;
    for (n = 2; n <= (P + 1) / 2; n++)
      for (m = n; n + m <= P + 1; m++)
        choose(0, 1, P);
    assert((trial == array<int, 4>({204, 4623, 124010, 18359})[P - 8]));
    cout << "p=" << P << " matrices=" << total << " patterns=" << filtered
         << " extensions=" << trial << endl;
  }
}
