// Alternative J check, projecting each triple in a link to its common tens.
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#ifdef NDEBUG
#error Enable assertions
#endif
int main(int argc, char **argv) {
    assert(argc == 2);
    std::array<std::array<unsigned,10>,934> link{};
    std::ifstream graphs("links19.txt"), rows(argv[1]);
    for (auto &g : link) {
        int n;
        assert(graphs >> n && 8 <= n && n <= 10);
        for (int j = 0; j < n; ++j) assert(graphs >> g[j]);
    }
    int i, n, t, h, f, minEdges;
    int all = 0, count = 0, tenTriples = 0;
    while (rows >> i >> n >> t >> h >> f >> minEdges) {
        ++all;
        if (n != 10) continue;
        ++count;
        int k = __builtin_popcount(f);
        tenTriples += k*(k-1)*(k-2)/6;
        auto &g = link.at(i);
        for (int a = 0; a < n; ++a)
            for (int b = 0; b < a; ++b)
                for (int c = 0; c < b; ++c)
                    assert(__builtin_popcount(g[a] & g[b] & g[c] & f) < 3);
    }
    assert(rows.eof() && all == 163443 && count == 93939 && tenTriples == 36033);
    std::cout << count << " ten links, " << tenTriples << " ten-neighbour triples, no J witness\n";
}
