// This file includes the same verified head search used in the initial census.
#define main preliminary_main
#include "rapid.cpp"
#undef main
bool safe(int *a, int width) {
  if (test(a))
    return true;
  copy(a, a + 12, A);
  rowWidth = width;
  nt = 0;
  for (int i = 1; i < 12; i++)
    for (int j = 0; j < i; j++)
      if (A[i] & bit(j))
        for (int b = A[i] & A[j] & (bit(j) - 1); b; b &= b - 1)
          T[nt++] = bit(i) | bit(j) | (b & -b);
  ++serial;
  memset(cnt, 0, sizeof cnt);
  unsigned seed = 12345;
  for (int j = 0; j < 4; j++) {
    if (j)
      for (int h = nt - 1; h > 0; h--) {
        seed = seed * 1664525u + 1013904223u;
        swap(T[h], T[(seed >> 8) % (h + 1)]);
      }
    budget = j < 2 ? 2000 : 12000;
    memset(red, 0, sizeof red);
    if (dfs<true>(0, 0, 0))
      return true;
  }
  return false;
}
bool independent(int *a, int m) {
  for (int p = m; p; p &= p - 1)
    if (a[first(p)] & m)
      return false;
  return true;
}
bool viable(int *a, int x, bool show) {
  int h = a[x], d = pc(h), must = 0, avoid = 0;
  vector<int> possible;
  for (int p = h; p; p &= p - 1) {
    int i = first(p), c = pc(a[i] & h);
    if (c > 4)
      return false;
    if (c == 4)
      avoid |= bit(i);
    if (d == 7 && c == 0)
      return false;
    if (d == 7 && c == 1)
      must |= bit(i);
  }
  // A row m plus x has size at most six. Its centre also sees v and
  // at least two S-neighbours. A common S edge gives at most 3 hits in h.
  for (int m = 0; m < 4096; m++) {
    if (m & (bit(x) | avoid) || pc(m) > 5 || pc(m & h) > 3)
      continue;
    if (d == 7 && (!(m & h) || pc(must & ~m) > 3))
      continue;
    int row = m | bit(x);
    bool tf = true;
    for (int p = row; p; p &= p - 1)
      if (!independent(a, a[first(p)] & row)) {
        tf = false;
        break;
      }
    if (!tf)
      continue;
    int b[12];
    for (int i = 0; i < 12; i++)
      b[i] = i == x ? m : ((a[i] & ~bit(x)) | ((m & bit(i)) ? bit(x) : 0));
    if (safe(b, max(7, d + 1)))
      continue;
    if (show)
      cout << " " << m;
    if (d <= 6 && !show)
      return true;
    if (d == 7 && !show)
      for (int r : possible)
        if (!(r & m & h) && !(must & ~(r | m)) && independent(a, r & m))
          return true;
    possible.push_back(m);
  }
  return show;
}
int main(int argc, char **argv) {
  char line[32];
  int count = 0, left = 0;
  bool show = argc > 1;
  while (fgets(line, 32, stdin)) {
    assert(strlen(line) == 13 && line[0] == 75);
    count++;
    int a[12] = {};
    for (int i = 1, k = 0; i < 12; i++)
      for (int j = 0; j < i; j++, k++)
        if ((line[1 + k / 6] - 63) >> (5 - k % 6) & 1)
          a[i] |= bit(j), a[j] |= bit(i);
    if (show)
      cout << string(line, 12);
    bool ok = true;
    for (int d = 7; d >= (show ? 5 : 6) && ok; d--)
      for (int x = 0; x < 12; x++)
        if (pc(a[x]) == d) {
          if (show)
            cout << " ; " << x;
          if (!viable(a, x, show)) {
            ok = false;
            break;
          }
        }
    if (show)
      cout << endl;
    else if (ok) {
      fputs(line, stdout);
      left++;
    }
  }
  assert(feof(stdin) && !ferror(stdin));
  cerr << count << " " << left << endl;
}
