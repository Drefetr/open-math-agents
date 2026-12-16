// Compile with exchange.cpp's orientation routines (see build9.sh).
#include "orientation.hpp"
#include <cstring>
// All rows below are triangle-free. For each vertex or edge, a collection
// of pairwise incompatible forced masks requires distinct outside rows.
bool capacity(const vector<int> &F, int width) {
  for (int i = 0; i < n; i++)
    for (int j = 0; j <= i; j++) {
      if (i != j && !edge(i, j))
        continue;
      int cap = i == j ? 9 - sizeOf(adj[i]) : 4 - sizeOf(adj[i] & adj[j]);
      if (cap < 0)
        return true;
      int target = bit(i) | bit(j);
      vector<int> chosen;
      for (int m : F)
        if ((m & target) == target) {
          bool add = true;
          for (int b : chosen)
            if (sizeOf(m | b) <= width && triangleFree(m | b)) {
              add = false;
              break;
            }
          if (add)
            chosen.push_back(m);
          if (int(chosen.size()) > cap)
            return true;
        }
    }
  return false;
}
bool eliminate(int width, bool deep) {
  buildTriangles();
  if (orient(-1, 1500) || orient(-1, 30000))
    return true;
  for (int i = 0; i < n; i++) {
    if (sizeOf(adj[i]) > 9)
      return true;
    for (int p = adj[i]; p; p &= p - 1)
      if (sizeOf(adj[i] & adj[__builtin_ctz(p)]) > 4)
        return true;
  }
  if (tripartite())
    return true;
  vector<int> F;
  if (overload(3000, F, width) || capacity(F, width))
    return true;
  if (deep && (overload(50000, F, width) || capacity(F, width)))
    return true;
  return false;
}
// x has at most three neighbours outside the residual. When that set
// contains an edge, every centre u meeting all those edges gives a mask.
int swaps(const int *old, int x, bool show, bool deep) {
  int d = sizeOf(old[x]), hits = 0;
  for (int m = 0; m < bit(n); m++) {
    if ((m & bit(x)) || sizeOf(m) > 5)
      continue;
    int meet = sizeOf(m & old[x]);
    // The edge xu has at least one common neighbour outside R.
    if (meet > 3)
      continue;
    if (d == 7) {
      if (meet < 1)
        continue;
      bool bad = false;
      for (int p = old[x]; p; p &= p - 1) {
        int i = __builtin_ctz(p), c = sizeOf(old[x] & old[i]);
        if (c == 0 || ((m & bit(i)) && c == 4))
          bad = true;
      }
      if (bad)
        continue;
    }
    bool tf = true;
    int row = m | bit(x);
    for (int p = row; p && tf; p &= p - 1) {
      int i = __builtin_ctz(p);
      for (int q = old[i] & row; q; q &= q - 1)
        if (old[__builtin_ctz(q)] & old[i] & row)
          tf = false;
    }
    if (!tf)
      continue;
    for (int i = 0; i < n; i++)
      adj[i] = i == x ? m : ((old[i] & ~bit(x)) | ((m & bit(i)) ? bit(x) : 0));
    if (eliminate(n == 11 ? 9 : max(7, d + 1), deep))
      continue;
    hits++;
    if (show)
      cout << " " << m;
    else
      return hits;
  }
  return hits;
}
int main(int argc, char **argv) {
  check(argc == 2);
  string mode = argv[1];
  n = (mode == "enlarge" || mode == "special") ? 11 : 12;
  static FastInput fin;
  char line[64];
  int len;
  int total = 0, left = 0;
  while (fin.nextLine(line, len)) {
    total++;
    U code = readGraphBasic(line, len);
    int old[12];
    copy(adj, adj + n, old);
    if (mode == "enlarge") {
      int best = 0;
      for (int i = 0; i < n; i++)
        best = max(best, sizeOf(adj[i]));
      if (best <= 7 && !eliminate(9, true))
        cout << code << "\n";
      continue;
    }
    if (mode == "special" || mode == "detail") {
      cout << code;
      for (int i = 0; i < n; i++)
        if (sizeOf(old[i]) >= (n == 11 ? 6 : 5)) {
          cout << " ; " << i;
          swaps(old, i, true, true);
        }
      cout << endl;
      continue;
    }
    check(mode == "screen");
    bool ok = false;
    for (int d = 7; d >= 6 && !ok; d--)
      for (int i = 0; i < n && !ok; i++)
        if (sizeOf(old[i]) == d)
          ok = !swaps(old, i, false, false);
    if (!ok) {
      copy(old, old + n, adj);
      ok = eliminate(6, true);
    }
    if (!ok) {
      left++;
      cout << code << endl;
    }
  }
  check(feof(stdin) && !ferror(stdin));
  cerr << mode << " " << total << " " << left << endl;
}
