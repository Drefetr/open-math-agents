// Two decision proofs for the 150-vertex circulant. Build without NDEBUG.
#include <cassert>
#include <algorithm>
#include <cstdint>
#include <cstdio>
#ifdef NDEBUG
#error Assertions required
#endif

using mask = __uint128_t;
constexpr int n = 127;
constexpr mask bit(int x) { return mask(1) << x; }
constexpr mask all = bit(n) - 1;
int first(mask x) {
    auto lo = std::uint64_t(x);
    return lo ? __builtin_ctzll(lo) : 64 + __builtin_ctzll(std::uint64_t(x >> 64));
}
int size_of(mask x) {
    return __builtin_popcountll(x) + __builtin_popcountll(x >> 64);
}

// Remove candidates in reverse order of a greedy partition into cliques.
mask adj[n];
std::uint64_t calls = 0;
bool grow(mask left, int need) {
    ++calls;
    if (need == 0) return true;
    if (size_of(left) < need) return false;
    int end[n+1], a[n], count = 0, blocks = 0;
    mask rest = left;
    while (rest) {
        mask pick = rest;
        while (pick) {
            int i = first(pick);
            a[count++] = i;
            rest ^= bit(i);
            pick &= rest & adj[i];
        }
        end[++blocks] = count;
    }
    end[0] = 0;
    while (blocks >= need) {
        while (count > end[blocks-1]) {
            int i = a[--count];
            left ^= bit(i);
            if (grow(left & ~adj[i], need-1)) return true;
        }
        --blocks;
    }
    return false;
}

// Independent construction and recursion. Exclude a set of at least
// 'need' in U by branching on the highest possible remaining element,
// with a matching bound and an extra spacing restriction.
mask forbidden[n];
std::uint64_t nodes = 0;
bool second(mask u, int need) {
    ++nodes;
    if (need <= 0) return true;
    int spare = size_of(u) - need;
    if (spare < 0) return false;
    mask f = u;
    while (f) {
        int i = first(f);
        f &= f-1;
        mask t = f & forbidden[i];
        if (t) {
            f ^= t & -t;
            if (--spare < 0) return false;
        }
    }
    // Each branch takes the largest remaining element or discards it.
    auto hi = std::uint64_t(u >> 64);
    int j = hi ? 127 - __builtin_clzll(hi) : 63 - __builtin_clzll(std::uint64_t(u));
    u ^= bit(j);
    return second(u & ~forbidden[j],need-1) || second(u,need);
}

int main() {
    // After taking zero the 127 available labels fit in one mask.
    bool jump[150]={};
    for (int d : {5,15,18,24,25,26,32,60,68,70,74}) jump[d] = jump[150-d] = true;
    int label[n], count = 0;
    for (int i=1;i<150;i++) {
        if (!jump[i]) {
            assert(count < n);
            label[count++] = i;
        }
        for (int j=1;j<150;j++)
            if (jump[i] && jump[j]) assert(!jump[(i+150-j)%150]);
    }
    assert(count == n);
    for (int i=0;i<n;i++) for (int j=0;j<n;j++)
        if (jump[(label[i]+150-label[j])%150]) adj[i] |= bit(j);
    assert(!grow(all,23));
    std::printf("150: 1650 edges, alpha <= 23, clique partition %llu calls\n",
                (unsigned long long)calls);
    std::fflush(stdout);

    // Rotate a shortest gap to start at zero. 24 gaps sum to 150.
    auto edge = [](int x, int y) {
        int d = (x+150-y)%150;
        switch (std::min(d,150-d)) {
            case 5: case 15: case 18: case 24: case 25: case 26: case 32: case 60: case 68: case 70: case 74: return true;
            default: return false;
        }
    };
    for (int i=0;i<150;i++) for (int j=0;j<150;j++)
        if (edge(0,i) && edge(0,j)) assert(!edge(i,j));
    for (int g=1;g*24<=150;g++) if (!edge(0,g)) {
        int v[n], m = 0;
        for (int i=2*g;i<=150-g;i++) if (!edge(0,i) && !edge(g,i)) {
            assert(m < n);
            v[m++] = i;
        }
        for (int i=0;i<m;i++) {
            forbidden[i] = 0;
            for (int j=0;j<m;j++) {
                int d = std::max(v[i],v[j])-std::min(v[i],v[j]);
                if (edge(v[i],v[j]) || std::min(d,150-d)<g)
                    forbidden[i] |= bit(j);
            }
        }
        assert(!second(bit(m)-1,22));
        std::printf("gap %d, cumulative matching recursion %llu nodes\n",g,
                    (unsigned long long)nodes);
        std::fflush(stdout);
    }
}
