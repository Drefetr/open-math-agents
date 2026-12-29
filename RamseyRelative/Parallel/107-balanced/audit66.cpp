// Exhaust every independent set, without a bound from a clique cover.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>

using Mask = unsigned __int128;
constexpr unsigned n = 66;
std::array<Mask, n> adj{};
std::array<std::uint64_t, n+1> count{};

void visit(Mask candidates, unsigned size) {
    ++count[size];
    while (candidates) {
        std::uint64_t lo = candidates;
        unsigned i = lo ? std::countr_zero(lo)
                        : 64 + std::countr_zero(std::uint64_t(candidates >> 64));
        candidates &= candidates - 1;
        visit(candidates & ~adj[i], size + 1);
    }
}

int main() {
    std::string g;
    if (!(std::cin >> g) || g.size() != 362 || g.substr(0, 4) != "~?@A") return 1;
    unsigned pos = 4, bit = 32, edges = 0;
    for (unsigned j = 1; j < n; ++j) {
        for (unsigned i = 0; i < j; ++i) {
            if (g[pos] < 63 || g[pos] > 126) return 1;
            if ((g[pos] - 63) & bit) {
                if (adj[i] & adj[j]) return 1;
                adj[i] |= Mask{1} << j;
                adj[j] |= Mask{1} << i;
                ++edges;
            }
            bit >>= 1;
            if (!bit) {
                ++pos;
                bit = 32;
            }
        }
    }
    visit((Mask{1} << n) - 1, 0);
    for (unsigned i = 0; i <= n && count[i]; ++i)
        std::cout << i << " " << count[i] << "\n";
    return edges == 420 && count[13] == 69092 && count[14] == 0 ? 0 : 1;
}
