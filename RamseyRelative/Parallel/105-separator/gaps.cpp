// Check the circulant by ordering the vertices from a rotation
// whose cyclic gap sums never exceed the corresponding average.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <initializer_list>

using Word = std::uint64_t;
constexpr int n = 159, target = 25;
struct Set { Word a, b, c; };
Set forbidden[n];
bool adjacent[n][n];

void insert(Set &s, int x) {
    (x < 64 ? s.a : x < 128 ? s.b : s.c) |= Word(1) << (x % 64);
}

int first(Set s) {
    if (s.a) return __builtin_ctzll(s.a);
    if (s.b) return 64 + __builtin_ctzll(s.b);
    if (s.c) return 128 + __builtin_ctzll(s.c);
    return n;
}

void extend(Set s, int k) {
    if (k == target) {
        std::fputs("independent 25-set found\n", stderr);
        std::abort();
    }
    while (true) {
        int x = first(s);
        if (x > n * k / target) return;
        if (x < 64) s.a &= s.a - 1;
        else if (x < 128) s.b &= s.b - 1;
        else s.c &= s.c - 1;
        Set t = forbidden[x];
        extend({s.a & ~t.a, s.b & ~t.b, s.c & ~t.c}, k + 1);
    }
}

int main() {
    for (int x = 0; x < n; ++x) {
        for (int d : {1, 7, 11, 19, 24, 34, 36, 46, 52, 64, 69, 78}) {
            int y = (x + d) % n;
            adjacent[x][y] = adjacent[y][x] = true;
            insert(forbidden[x], y);
            insert(forbidden[y], x);
        }
    }
    for (int x = 0; x < n; ++x)
        for (int y = 0; y < n; ++y)
            if (adjacent[x][y])
                for (int z = 0; z < n; ++z)
                    if (adjacent[x][z] && adjacent[y][z]) return 2;

    Set pool{};
    for (int i = 1; i < n; ++i) if (!adjacent[0][i]) insert(pool, i);
    extend(pool, 1);
    std::puts("gaps: triangle-free, no independent 25-set");
}
