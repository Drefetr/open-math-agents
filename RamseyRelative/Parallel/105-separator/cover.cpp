// Check the same bound by branching in reverse greedy clique order.
// Only the translation putting one selected point at zero is used.
#include <cstdint>
#include <cstdio>
#include <initializer_list>

using Word = std::uint64_t;
struct Set {
    Word a, b, c;
    bool any() const { return a || b || c; }
    int size() const {
        return __builtin_popcountll(a) + __builtin_popcountll(b) + __builtin_popcountll(c);
    }
    int first() const {
        if (a) return __builtin_ctzll(a);
        if (b) return 64 + __builtin_ctzll(b);
        return 128 + __builtin_ctzll(c);  // called only on nonempty sets
    }
    void erase(int i) {
        (i < 64 ? a : i < 128 ? b : c) &= ~(Word(1) << (i % 64));
    }
    Set operator&(Set t) const { return {a & t.a, b & t.b, c & t.c}; }
    Set without(Set t) const { return {a & ~t.a, b & ~t.b, c & ~t.c}; }
};
constexpr int n = 159;
Set row[n];

bool reaches(Set s, int need) {
    if (need == 1) return s.any();
    int index[n], count = 0, k = 0;
    Set u = s;
    while (u.any()) {
        if (k + u.size() < need) return false;
        ++k;
        Set clique = u;
        do {
            int x = clique.first();
            u.erase(x);
            if (k >= need) index[count++] = x;
            clique = clique & row[x];
        } while (clique.any());
    }
    // Each branch fixes the last selected point in the cover ordering.
    while (count) {
        int x = index[--count];
        s.erase(x);
        Set next = s.without(row[x]);
        if (next.size() >= need - 1 && reaches(next, need - 1)) return true;
    }
    return false;
}

int main() {
    for (int i = 0; i < n; ++i) {
        Word w[3] = {};
        for (int d : {1, 7, 11, 19, 24, 34, 36, 46, 52, 64, 69, 78})
            for (int sign : {-1, 1}) {
                int b = (i + n + sign * d) % n;
                w[b / 64] |= Word(1) << (b % 64);
            }
        row[i] = {w[0], w[1], w[2]};
    }
    for (int i = 0; i < n; ++i) {
        if (row[i].size() != 24) return 2;
        Set u = row[i];
        while (u.any()) {
            int x = u.first();
            if ((row[i] & row[x]).any()) return 3;
            u.erase(x);
        }
    }
    Set pool = {~Word(1), ~Word(0), (Word(1) << (n - 128)) - 1};
    if (reaches(pool.without(row[0]), 24)) return 1;
    std::puts("cover: triangle-free, no independent 25-set");
}
