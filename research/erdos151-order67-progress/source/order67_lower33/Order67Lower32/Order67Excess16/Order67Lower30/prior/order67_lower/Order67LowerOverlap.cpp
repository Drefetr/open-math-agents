// Overlap test for the minimum-edge triangle-free comparisons of orders 37
// through 39. See Order67LowerOverlap.md for the proof and
// Order67LowerOverlap.py for inputs.
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U = uint32_t;
using H = uint64_t;
int cnt(U m) { return __builtin_popcount(m); }
int bit(U m) { return __builtin_ctz(m); }
U one(int i) { return U(1) << i; }
#define EACH(i, set)                                                           \
  for (U ix##i = (set), i; ix##i && (i = bit(ix##i), 1); ix##i &= ix##i - 1)
using G = array<U, 32>;
vector<G> graphs;
int n, d, N;
G decode(string s) {
  assert(s[0] - 63 == N && int(s.size()) == 1 + (N * (N - 1) / 2 + 5) / 6);
  G g = {};
  int k = 0;
  for (int i = 0; i < N; i++)
    for (int j = 0; j < i; j++, k++) {
      if (((s[1 + k / 6] - 63) >> (5 - k % 6)) & 1) {
        g[i] |= one(j);
        g[j] |= one(i);
      }
    }
  return g;
}
bool indep(const G &g, U m, int k) {
  if (k <= 0)
    return true;
  while (cnt(m) >= k) {
    int i = bit(m);
    m &= m - 1;
    if (indep(g, m & ~g[i], k - 1))
      return true;
  }
  return false;
}
H mix(H x) {
  x ^= x >> 30;
  x *= 0xbf58476d1ce4e5b9ULL;
  x ^= x >> 27;
  x *= 0x94d049bb133111ebULL;
  return x ^ (x >> 31);
}
struct Stub {
  int id, y;
  U Q;
  array<H, 32> color;
};
map<H, vector<Stub>> groups;
// For a residual and one possible opposite root, colour its remaining
// overlap Q invariantly. Hash collisions only add comparisons. The actual
// isomorphism check below compares every adjacency exactly.
void build(int id, int y) {
  const G &g = graphs[id];
  U M = g[y];
  if (cnt(M) > d)
    return;
  U Q = (~U(0) >> (32 - N)) & ~(M | one(y));
  Stub s = {id, y, Q, {}};
  EACH(i, Q) s.color[i] = cnt(g[i] & Q);
  for (int k = 0; k < 10; k++) {
    auto old = s.color;
    EACH(i, Q) {
      H t = mix(old[i] + 101);
      EACH(j, g[i] & Q) t += mix(old[j] + 3);
      s.color[i] = mix(t);
    }
  }
  H h = 0;
  EACH(i, Q) h += mix(s.color[i]);
  groups[h].push_back(s);
}
long long nt[20], total;
int maxD[11], weight[11], budget, e, E;
int canUse[6592][32] = {};
// The two residuals are matched on Q. aa and bb are their disjoint sides,
// with labels from the first and second residual respectively. side rewrites
// the Q contacts of bb into the coordinate system of the first residual.
void test(const Stub &a, const Stub &b, int pi[]) {
  nt[1]++;
  const G &A = graphs[a.id];
  const G &B = graphs[b.id];
  G side = {};
  EACH(i, B[b.y]) EACH(j, B[i] & b.Q) side[i] |= one(pi[j]);
  U aa = A[a.y], bb = B[b.y];
  U cross[32] = {};
  EACH(i, aa) EACH(j, bb) {
    // forced nonedge if both have a common contact in the overlap
    if ((A[i] & side[j]) == 0)
      cross[i] |= one(j);
  }
  nt[2]++;
  int cost = 0;
  EACH(i, a.Q) {
    int dx = cnt(A[i]);
    EACH(j, bb) dx += !!(side[j] & one(i));
    if (dx >= 11)
      return;
    if (dx >= 7)
      cost += weight[dx];
  }
  if (cost > budget)
    return;
  nt[4]++;
  for (U u = aa; u; u = (u - 1) & aa) {
    U rem = a.Q;
    U ys = bb;
    EACH(i, u) rem &= ~A[i], ys &= ~cross[i];
    for (U v = ys; v; v = (v - 1) & ys) {
      U live = rem;
      EACH(j, v) live &= ~side[j];
      if (cnt(u) + cnt(v) >= 3 && indep(A, live, 11 - cnt(u) - cnt(v)))
        return;
    }
  }
  int w = d - cnt(aa);
  assert(w >= 0 && w <= 3);
  int eQ = 0;
  EACH(i, a.Q) eQ += cnt(A[i] & a.Q);
  eQ /= 2;
  // P edges remain to assign across the sides or from common neighbours into Q.
  int P = e - 2 * E + eQ - 2 * w;
  int lo = max(0, P - 8 * w), hi = P - 2 * w;
  if (hi < lo)
    return;
  int adjQ[32] = {}, adjA[32] = {}, adjB[32] = {};
  int dd = 0;
  EACH(i, a.Q) {
    adjQ[i] = cnt(A[i]);
    EACH(j, bb) adjQ[i] += !!(side[j] & one(i));
    dd += max(0, 4 - adjQ[i]);
    if (adjQ[i] + w < 4 || adjQ[i] > 10)
      return;
  }
  hi = min(hi, P - dd);
  if (hi < lo)
    return;
  EACH(i, aa) adjA[i] = cnt(A[i]);
  EACH(j, bb) adjB[j] = cnt(side[j]) + 1;
  int jj[32] = {}, eneed = 0;
  EACH(i, aa) {
    if (adjA[i] + cnt(cross[i]) < 4)
      return;
    eneed += max(0, 4 - adjA[i]);
    EACH(j, cross[i]) jj[j]++;
  }
  if (eneed > hi)
    return;
  eneed = 0;
  EACH(j, bb) {
    if (adjB[j] + jj[j] < 4)
      return;
    eneed += max(0, 4 - adjB[j]);
  }
  if (eneed > hi)
    return;
  nt[5]++;
  U ed[32] = {};
  // Enumerate all possible cross edges row by row. Each fixed side vertex
  // has its exact degree. Its neighbours already have valid lower bounds.
  auto dfs = [&](auto &rec, U left, int k) -> void {
    if (k > hi)
      return;
    if (left) {
      int i = bit(left);
      int dd = d;
      EACH(j, A[i] & a.Q) dd += max(4, adjQ[j]);
      for (U v = cross[i];; v = (v - 1) & cross[i]) {
        int deg = adjA[i] + cnt(v);
        int D = dd;
        EACH(j, v) D += max(4, adjB[j] + 1);
        if (k + cnt(v) <= hi && deg >= 4 && deg <= 10 && D <= maxD[deg]) {
          adjA[i] += cnt(v);
          ed[i] = v;
          EACH(j, v) adjB[j]++;
          rec(rec, left ^ one(i), k + cnt(v));
          EACH(j, v) adjB[j]--;
          adjA[i] -= cnt(v);
        }
        if (!v)
          break;
      }
      return;
    }
    if (k < lo)
      return;
    int C = 0;
    EACH(i, aa) {
      int D = d;
      EACH(j, A[i] & a.Q) D += max(4, adjQ[j]);
      EACH(j, ed[i]) D += adjB[j];
      if (D > maxD[adjA[i]])
        return;
      C += weight[adjA[i]];
    }
    EACH(j, bb) {
      if (adjB[j] < 4 || adjB[j] > 10)
        return;
      int D = d;
      EACH(i, side[j]) D += max(4, adjQ[i]);
      EACH(i, aa) if (ed[i] & one(j)) D += adjA[i];
      if (D > maxD[adjB[j]])
        return;
      C += weight[adjB[j]];
    }
    int slack = P - k;
    EACH(i, a.Q) {
      int D = 0;
      EACH(j, A[i] & a.Q) D += max(4, adjQ[j]);
      EACH(j, A[i] & aa) D += adjA[j];
      EACH(j, bb) if (side[j] & one(i)) D += adjB[j];
      int lo = 0;
      while (lo <= w &&
             (adjQ[i] + lo < 4 || D + 4 * lo > maxD[min(10, adjQ[i] + lo)]))
        lo++;
      if (lo > w || adjQ[i] + lo > 10)
        return;
      slack -= lo;
      if (adjQ[i] + lo >= 7)
        C += weight[adjQ[i] + lo];
    }
    if (slack < 0 || C > budget)
      return;
    nt[6]++;
    for (U u = aa; u; u = (u - 1) & aa) {
      U rem = a.Q;
      U ys = bb;
      EACH(i, u) rem &= ~A[i], ys &= ~ed[i];
      for (U v = ys; v; v = (v - 1) & ys) {
        U live = rem;
        EACH(j, v) live &= ~side[j];
        if (cnt(u) + cnt(v) >= 3 && indep(A, live, 11 - cnt(u) - cnt(v)))
          return;
      }
    }
    int needed = P - k;
    // minapp gives lower bounds for the missing degrees into the common
    // neighbours.
    int minapp[32] = {};
    if (w == 0) {
      nt[7]++;
      canUse[a.id][a.y] = canUse[b.id][b.y] = 1;
      return;
    }
    int newmin = 4;
    while (newmin <= 10 && maxD[newmin] < 2 * d + (newmin - 2) * 4)
      newmin++;
    if (needed < (newmin - 2) * w)
      return;
    int rem;
    while (true) {
      rem = needed;
      bool change = false;
      EACH(i, a.Q) {
        int D = 0;
        EACH(j, A[i] & a.Q) D += adjQ[j] + minapp[j];
        EACH(j, A[i] & aa) D += adjA[j];
        EACH(j, bb) if (side[j] & one(i)) D += adjB[j];
        int q = minapp[i];
        while (q <= w && (adjQ[i] + q < 4 || adjQ[i] + q > 10 ||
                          D + newmin * q > maxD[adjQ[i] + q]))
          q++;
        if (q > w)
          return;
        if (q != minapp[i]) {
          change = true;
          minapp[i] = q;
        }
        rem -= q;
      }
      if (rem < 0)
        return;
      if (!change)
        break;
    }
    nt[11]++;
    EACH(i, aa) {
      int V = d;
      EACH(j, A[i] & a.Q) V += adjQ[j] + minapp[j];
      EACH(j, ed[i]) V += adjB[j];
      if (V > maxD[adjA[i]])
        return;
    }
    EACH(j, bb) {
      int V = d;
      EACH(i, side[j]) V += adjQ[i] + minapp[i];
      EACH(i, aa) if (ed[i] & one(j)) V += adjA[i];
      if (V > maxD[adjB[j]])
        return;
    }
    nt[12]++;
    int upper = min(10, 2 + needed / w);
    U allowed = 0, must = 0;
    EACH(i, a.Q) {
      if (minapp[i] == w)
        must |= one(i);
      if (minapp[i] || rem)
        allowed |= one(i);
    }
    // all necessary candidates for a neighbourhood of one smallest common
    // neighbour
    auto possible = [&](auto &go, U rest, U S, int left, int p,
                        long sum) -> bool {
      if (sum + 4 * left > maxD[p])
        return false;
      if (left) {
        while (cnt(rest) >= left) {
          int i = bit(rest);
          rest &= rest - 1;
          if (go(go, rest & ~A[i], S | one(i), left - 1, p,
                 sum + adjQ[i] + max(1, minapp[i])))
            return true;
        }
        return false;
      }
      if ((must & ~S) != 0)
        return false;
      int delta = 0;
      EACH(i, S) delta += minapp[i] == 0;
      if (delta > rem)
        return false;
      for (U u = aa; u; u = (u - 1) & aa) {
        U avail = a.Q & ~S;
        U ys = bb;
        EACH(i, u) avail &= ~A[i], ys &= ~ed[i];
        for (U v = ys; v; v = (v - 1) & ys) {
          U live = avail;
          EACH(j, v) live &= ~side[j];
          if (cnt(u) + cnt(v) >= 2 && indep(A, live, 10 - cnt(u) - cnt(v)))
            return false;
        }
      }
      return true;
    };
    bool yes = false;
    for (int p = newmin; p <= upper; p++)
      if (possible(possible, allowed, 0, p - 2, p, 2 * d)) {
        yes = true;
        break;
      }
    if (!yes)
      return;
    nt[13]++;

    nt[7 + w]++;
    canUse[a.id][a.y] = canUse[b.id][b.y] = 1;
  };
  dfs(dfs, aa, 0);
}
// Recursively enumerate every isomorphism Q_b -> Q_a.
void dfs(const Stub &a, const Stub &b, int pi[], U left, U right) {
  if (!left) {
    test(a, b, pi);
    return;
  }
  const G &A = graphs[a.id];
  const G &B = graphs[b.id];
  U i = bit(left);
  EACH(j, right) if (b.color[i] == a.color[j]) {
    bool ok = true;
    EACH(k, b.Q & ~left) if (bool(B[i] & one(k)) != bool(A[j] & one(pi[k]))) {
      ok = false;
      break;
    }
    if (ok) {
      pi[i] = j;
      dfs(a, b, pi, left ^ one(i), right ^ one(j));
    }
  }
}
int main(int argc, char **argv) {
  assert(argc == 3);
  n = atoi(argv[1]);
  d = atoi(argv[2]);
  N = n - d - 1;
  assert((n == 37 && d == 5) || (n == 38 && (d == 5 || d == 6)) ||
         (n == 39 && d == 6));
  e = n == 37 ? 100 : n == 38 ? 109 : 118;
  E = N == 31 ? 73 : 81;
  const int T9[] = {40, 45, 51, 58, 66, 73, 81, 90, 99, 107, 117, 128, 139};
  budget = n == 37 ? 14 : n == 38 ? 30 : 29;
  for (int i = 0; i <= 10; i++) {
    int floor = T9[n - 1 - i - 26];
    maxD[i] = e - floor;
    weight[i] = i * i + floor -
                (n == 37   ? 4
                 : n == 38 ? 3
                           : 5) *
                    i -
                (n == 37   ? 78
                 : n == 38 ? 91
                           : 87);
    assert(weight[i] >= 0);
    if (i >= 7)
      assert(weight[i] >= weight[i - 1]);
  }
  string s;
  while (cin >> s) {
    G g = decode(s);
    int id = graphs.size();
    assert(id < 6592);
    graphs.push_back(g);
    for (int i = 0; i < N; i++)
      build(id, i);
  }
  assert(graphs.size() == (N == 31 ? 2657 : 6592));
  int pi[32];
  long long mx = 0;
  for (auto &[key, grp] : groups) {
    total += grp.size() * (grp.size() + 1) / 2;
    mx = max(mx, (long long)grp.size());
  }
  cerr << groups.size() << " groups, max " << mx << " total pairs " << total
       << endl;
  for (auto &[key, grp] : groups) {
    for (unsigned i = 0; i < grp.size(); i++)
      for (unsigned j = 0; j <= i; j++) {
        const Stub &a = grp[i];
        const Stub &b = grp[j];
        if (cnt(a.Q) != cnt(b.Q))
          continue;
        nt[0]++;
        dfs(a, b, pi, b.Q, a.Q);
      }
  }
  cout << "Order " << n << " degree " << d << ", isomorphisms " << nt[1]
       << ", survivors by common-neighbour count 0 through 3";
  for (int k = 7; k <= 10; k++)
    cout << " " << nt[k];
  cout << endl;
  int most = 0;
  for (unsigned i = 0; i < graphs.size(); i++) {
    most = max(most, accumulate(canUse[i], canUse[i] + 32, 0));
  }
  cout << "Maximum surviving positions per residual " << most << endl;
  if (d == 5 || n == 39)
    assert(most == 0);
  if (d == 6)
    assert(most <= 2 && nt[7] == 0 && nt[8] == 0 && nt[10] == 0);
}
