// Fast verified orientation screen. Input is nauty graph6, order 12.
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;
int A[12], T[220], nt, head[12], red[12], budget;
inline int bit(int i) { return 1 << i; }
inline int first(int p) { return __builtin_ctz(p); }
inline int pc(int m) { return __builtin_popcount(m); }
int rowWidth = 6;
int seen[4096], serial, groups[156][4], cnt[156];
bool together(int m) {
  if (pc(m) > rowWidth)
    return false;
  for (int i = 0; i < nt; i++)
    if ((T[i] & m) == T[i])
      return false;
  return true;
}
bool extra(int k, int bound, int m) {
  if (bound > 4)
    return false;
  for (int i = 0; i < cnt[k]; i++)
    if (together(m | groups[k][i]))
      return false;
  if (cnt[k] >= bound)
    return true;
  groups[k][cnt[k]++] = m;
  return false;
}
bool record(int m) {
  if (!m)
    return true;
  seen[m] = serial;
  for (int p = m; p; p &= p - 1) {
    int i = first(p);
    for (int q = A[i] & m & (bit(i) - 1); q; q &= q - 1) {
      int j = first(q);
      if (extra(12 + 12 * i + j, 4 - pc(A[i] & A[j]), m))
        return true;
    }
    if (extra(i, 9 - pc(A[i]), m))
      return true;
  }
  return false;
}
bool verify(int used, int conflict) {
  int R[12] = {};
  for (int p = used; p; p &= p - 1) {
    int i = first(p), j = head[i];
    assert(A[i] & bit(j));
    R[i] |= bit(j);
    R[j] |= bit(i);
  }
  for (int i = 0; i < 12; i++)
    for (int p = A[i] & (bit(i) - 1); p; p &= p - 1) {
      int j = first(p);
      if (R[i] & bit(j)) {
        assert(!(R[i] & R[j]));
        continue;
      }
      assert(!(A[i] & A[j] & ~(R[i] | R[j])));
      if ((used & bit(i)) && (used & bit(j))) {
        int m = bit(i) | bit(j) | bit(head[i]) | bit(head[j]);
        if (!(A[i] & A[j] & m))
          assert(m == conflict);
      }
    }
  return record(conflict);
}
template <bool force> bool dfs(int start, int used, int conflict) {
  if (--budget <= 0 || (conflict && seen[conflict] == serial))
    return false;
  for (; start < nt; start++) {
    int m = T[start], i = first(m), j = first(m & (m - 1));
    if (!((red[i] | red[j]) & m))
      break;
  }
  if (start == nt)
    return verify(used, conflict);
  int m = T[start];
  for (int a = m & ~used; a; a &= a - 1) {
    int x = first(a);
    for (int b = m ^ bit(x); b; b &= b - 1) {
      int y = first(b);
      if (red[x] & red[y])
        continue;
      bool ok = true;
      int c = conflict;
      for (int p = used & A[x] & ~(A[y] | bit(y)); p; p &= p - 1) {
        int w = first(p), z = head[w];
        if ((A[x] | bit(x)) & bit(z))
          continue;
        if (!force) {
          ok = false;
          break;
        }
        int f = bit(x) | bit(y) | bit(w) | bit(z);
        if ((c && c != f) || seen[f] == serial) {
          ok = false;
          break;
        }
        c = f;
      }
      if (!ok)
        continue;
      head[x] = y;
      red[x] |= bit(y);
      red[y] |= bit(x);
      if (dfs<force>(start + 1, used | bit(x), c))
        return true;
      red[x] ^= bit(y);
      red[y] ^= bit(x);
      if (budget <= 0 || (conflict && seen[conflict] == serial))
        return false;
    }
  }
  return false;
}
unsigned char good[1 << 21];
bool eligible(int *a, int D) {
  int best = 0;
  for (int i = 11; i >= 0; i--) {
    int h = a[i], d = pc(h);
    best = max(best, d);
    if (d != 7)
      continue;
    int t = 0, k = 0;
    for (int b = h; b; b &= b - 1) {
      int j = first(b);
      t |= _pext_u32(a[j], h & (bit(j) - 1)) << (k * (k - 1) / 2);
      k++;
    }
    if (!good[t])
      return false;
  }
  return best == D;
}
bool test(int *old) {
  int p[12], inv[12];
  iota(p, p + 12, 0);
  unsigned seed = 333333337;
  for (int r = 0; r < 13; r++) {
    if (r == 1)
      reverse(p, p + 12);
    if (r > 1)
      for (int i = 11; i > 0; i--) {
        seed = seed * 1664525u + 1013904223u;
        swap(p[i], p[(seed >> 8) % (i + 1)]);
      }
    if (!r)
      copy(old, old + 12, A);
    else {
      for (int i = 0; i < 12; i++)
        inv[p[i]] = i;
      for (int i = 0; i < 12; i++) {
        A[i] = 0;
        for (int j = old[p[i]]; j; j &= j - 1)
          A[i] |= bit(inv[first(j)]);
      }
    }
    nt = 0;
    for (int i = 11; i > 1; i--)
      for (int b = A[i] & (bit(i) - 1); b; b &= b - 1) {
        int j = first(b);
        for (int q = (b - 1) & b & A[j]; q; q &= q - 1)
          T[nt++] = bit(i) | bit(j) | (q & -q);
      }
    budget = r <= 6 ? 100 : 500;
    memset(red, 0, sizeof red);
    if (dfs<false>(0, 0, 0))
      return true;
  }
  return false;
}
int main(int argc, char **argv) {
  assert(argc >= 2);
  int D = atoi(argv[1]);
  long long total = 0, pass = 0, hard = 0, left = 0;
  if (D == 7) {
    ifstream f(argv[2], ios::binary);
    assert(f.read((char *)good, sizeof good));
  }
  char s[32];
  while (fgets(s, 32, stdin)) {
    assert(strlen(s) == 13 && s[0] == 75);
    total++;
    int old[12] = {};
    for (int i = 1, k = 0; i < 12; i++)
      for (int j = 0; j < i; j++, k++)
        if ((s[1 + k / 6] - 63) >> (5 - k % 6) & 1)
          old[i] |= bit(j), old[j] |= bit(i);
    if (!eligible(old, D))
      continue;
    pass++;
    if (test(old))
      continue;
    hard++;
    bool ok = false;
    copy(old, old + 12, A);
    nt = 0;
    for (int i = 1; i < 12; i++)
      for (int j = 0; j < i; j++)
        if (A[i] & bit(j))
          for (int b = A[i] & A[j] & (bit(j) - 1); b; b &= b - 1)
            T[nt++] = bit(i) | bit(j) | (b & -b);
    for (int round = 0; round < 2 && !ok; round++) {
      ++serial;
      memset(cnt, 0, sizeof cnt);
      unsigned seed = 12345;
      for (int j = 0; j < 3 + round; j++) {
        if (j)
          for (int h = nt - 1; h > 0; h--) {
            seed = seed * 1664525u + 1013904223u;
            swap(T[h], T[(seed >> 8) % (h + 1)]);
          }
        budget = round ? 18000 : 2000;
        memset(red, 0, sizeof red);
        if (dfs<true>(0, 0, 0)) {
          ok = true;
          break;
        }
      }
    }
    if (!ok) {
      left++;
      fputs(s, stdout);
    }
  }
  assert(feof(stdin) && !ferror(stdin));
  cerr << total << " " << pass << " " << hard << " " << left << endl;
  return 0;
}
