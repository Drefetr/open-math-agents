// Diagnostic rejection counts for the four-leaf reduction. The Lean proof does
// not import this program or any results from running it.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <regex>
#include <sstream>
#include <string>
#include <vector>

using Rows = std::array<unsigned, 13>;
using Caps = std::array<int, 13>;
constexpr unsigned full = (1u << 13) - 1;
constexpr unsigned leaves = 15u << 9;

struct Shape {
    Rows rows;
    Caps degrees{}, caps{};
    std::vector<unsigned> supports;

    explicit Shape(const Rows &input) : rows(input) {
        for (int i = 0; i < 13; ++i) {
            const int d = degrees[i] = std::popcount(rows[i]);
            caps[i] = std::min(7 + d, d <= 2 ? 8 : d <= 4 ? 9 : 10);
        }
        if (*std::max_element(caps.begin(), caps.end()) < 10) return;
        supports.push_back(0);
        for (int i = 0; i < 13; ++i) {
            const auto n = supports.size();
            for (std::size_t j = 0; j < n; ++j) {
                const unsigned s = supports[j];
                if (!(s & rows[i])) supports.push_back(s | (1u << i));
            }
        }
    }

    bool window(int root, int grade) const {
        constexpr int allowance[] = {19, 13, 7, 2};
        const bool maximum = root < 0;
        for (unsigned s : supports) {
            if (maximum ? (s & leaves) != leaves : (s & (1u << root)) != 0) continue;
            const int w = std::popcount(s);
            if (w > 12) continue;
            int cost = 0, eligible = 0;
            for (int j = 0; j < 13; ++j) {
                if (s & (1u << j)) {
                    cost += std::max(0, 7 - std::max(0, caps[j] - degrees[j]));
                    eligible += degrees[j] == 1 && caps[j] >= 8;
                } else if (j != root) {
                    cost += std::max(0, 2 - std::popcount(rows[j] & s));
                }
            }
            if (maximum) {
                if (cost <= 2) return true;
                continue;
            }
            const int t = std::popcount(rows[root] & s);
            for (int n = std::max({9, grade, w}); n <= 12; ++n) {
                if (n == 12 && eligible < 4) continue;
                const int u = n - grade, q = std::max(0, grade - u - t);
                if (degrees[root] <= t + u && w <= t + 2 * u && q <= n - w &&
                    cost + std::max(q, 2 - t) <= allowance[n - 9]) return true;
            }
        }
        return false;
    }

    int rejection() {
        if (supports.empty()) return 0;
        if (!window(-1, 12)) return 1;
        bool hasRoot = false;
        for (int i = 0; i < 9; ++i)
            if (caps[i] == 10 && window(i, 10)) hasRoot = true;
        if (!hasRoot) return 2;
        for (int pass = 0;; ++pass) {
            const Caps old = caps;
            for (int i = 0; i < 13; ++i) {
                while (caps[i] >= std::max(8, degrees[i]) && !window(i, caps[i])) --caps[i];
                if (caps[i] < std::max(6, degrees[i])) return 3 + pass;
            }
            if (*std::max_element(caps.begin(), caps.end()) < 10 || !window(-1, 12))
                return 3 + pass;
            if (caps == old) return -1;
        }
    }
};

int main(int argc, char **argv) {
    if (argc != 2) {
        std::cerr << "Supply Order67TriangleFreeAtlasNineLevel9.lean\n";
        return 2;
    }
    std::ifstream file(argv[1]);
    const std::regex rowPattern(R"(^#\[([0-9, ]+)\])");
    std::string line;
    unsigned graphs = 0, tried = 0, survivors = 0;
    std::array<unsigned, 64> counts{};
    while (std::getline(file, line)) {
        std::smatch match;
        if (!std::regex_search(line, match, rowPattern)) continue;
        std::string numbers = match[1];
        std::replace(numbers.begin(), numbers.end(), ',', ' ');
        std::istringstream input(numbers);
        Rows base{};
        for (int i = 0; i < 9; ++i) if (!(input >> base[i]) || base[i] >= 512) return 2;
        unsigned extra;
        if (input >> extra) return 2;
        for (int a = 0; a < 9; ++a) for (int b = a; b < 9; ++b)
        for (int c = b; c < 9; ++c) for (int d = c; d < 9; ++d) {
            Rows graph = base;
            const int parent[] = {a,b,c,d};
            for (int j = 0; j < 4; ++j) {
                graph[9 + j] = 1u << parent[j];
                graph[parent[j]] |= 1u << (9 + j);
            }
            const int result = Shape(graph).rejection();
            ++tried;
            if (result < 0) ++survivors; else ++counts.at(result);
        }
        ++graphs;
    }
    std::cout << graphs << " cores, " << tried << " attachments, " << survivors << " survivors\n";
    for (unsigned i = 0; i < counts.size(); ++i)
        if (counts[i]) std::cout << i << " " << counts[i] << "\n";
    return graphs != 1897 || tried != 939015 || survivors != 0;
}
