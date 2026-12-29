// Exhaustive verifier for the 35-index projection. C++17, no solver or input.
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
constexpr int n = 35, r = 8, budget = 7;
using Mask = std::uint64_t;
using Through = std::bitset<768>;
using Avoid = std::bitset<2592>;
using Single = std::bitset<750>;
using Edges = std::bitset<140>;
Mask adj[n] = {}, S;
int edge_id[n][n] = {};
int an = 0, bn = 0, pn = 0;
Avoid a[n];
Through b[n];
Single p[n];

Mask bit(int j) { return Mask(1) << j; }
int size(Mask x) { return __builtin_popcountll(x); }
void require(bool ok) {
    if (!ok) throw std::logic_error("projection lemma failed");
}

void graph() {
    int next = 0;
    for (int i = 0; i < n; ++i) {
        for (int d : {8, 12, 14, 17}) {
            int j = (i + d) % n;
            require(i != j && !(adj[i] & bit(j)));
            adj[i] |= bit(j);
            adj[j] |= bit(i);
            edge_id[i][j] = edge_id[j][i] = next++;
        }
    }
    require(next == 140);
    S = adj[0];
    for (int i = 0; i < n; ++i) {
        require(size(adj[i]) == r);
        for (int j = i + 1; j < n; ++j)
            require(bool(adj[i] & bit(j)) == !(adj[i] & adj[j]));
    }
}

// Every independent set occurs once in increasing order. Column i of
// each table records the supports in the indicated family containing i.
void supports(int lo, Mask x) {
    require(size(x) <= r);
    if (size(x) == r) {
        require(x & (S | bit(0))); // the closed star hits every support
        if (x & bit(0)) {
            require(bn < 768);
            for (int i = 0; i < n; ++i) if (x & bit(i)) b[i].set(bn);
            ++bn;
        } else {
            require(an < 2592);
            for (int i = 0; i < n; ++i) if (x & bit(i)) a[i].set(an);
            ++an;
            if (size(x & S) == 1) {
                require(pn < 750);
                for (int i = 0; i < n; ++i) if (x & bit(i)) p[i].set(pn);
                ++pn;
            }
        }
    }
    for (int j = lo; j < n; ++j)
        if (!(adj[j] & x)) supports(j + 1, x | bit(j));
}

struct Eligible {
    Mask outside;
    int e;
    Through missed;
    Edges edges;
};
std::vector<Eligible> rows;
std::array<long long, budget + 1> visits{}, hits{};
long long pairs = 0, small = 0, exceptional = 0, refinements = 0;

// The e <= budget condition is hereditary. Append one larger index and
// charge exactly its edges into the prefix. A hit has no A support left.
void project(int lo, Mask x, int e, const Avoid& left) {
    ++visits[e];
    if (left.none()) {
        ++hits[e];
        std::cout << "row " << x << "\n";
        require(size(x & ~S) <= e);
        Through missed;
        missed.set();
        Edges edges;
        for (int i = 0; i < n; ++i) if (x & bit(i)) {
            missed &= ~b[i];
            for (int j = i + 1; j < n; ++j)
                if (x & adj[i] & bit(j)) edges.set(edge_id[i][j]);
        }
        require(int(edges.count()) == e);
        rows.push_back({x & ~S, e, missed, edges});
    }
    for (int j = lo; j < n; ++j) {
        int f = e + size(adj[j] & x);
        if (f <= budget) project(j + 1, x | bit(j), f, left & ~a[j]);
    }
}

void common_nears() {
    for (std::size_t i = 0; i < rows.size(); ++i)
        for (std::size_t j = 0; j <= i; ++j) {
            const auto &x = rows[i], &y = rows[j];
            if ((x.edges | y.edges).count() <= budget) {
                ++pairs;
                require((x.missed & y.missed).any());
            }
        }
}

// For every small index set D, lost counts those i in S with no
// single-layer support through i avoiding D. If lost <= |D|, the
// required inequality follows already from |X minus S| <= e(X).
void losses(int lo, Mask D, int k, const Single& left) {
    ++small;
    int lost = 0;
    for (int i = 0; i < n; ++i)
        if ((S & bit(i)) && (left & p[i]).none()) ++lost;
    if (lost > k) {
        ++exceptional;
        for (const auto& x : rows) {
            if (x.outside & ~D) continue;
            ++refinements;
            int price = k + x.e - size(x.outside) + r - lost;
            Mask z = D & ~(x.outside | S);
            for (int j = 0; j < n; ++j)
                if (z & bit(j)) price += size(adj[j] & S & ~D);
            require(price >= r);
        }
    }
    if (k < budget)
        for (int j = lo; j < n; ++j)
            losses(j + 1, D | bit(j), k + 1, left & ~p[j]);
}
}

int main() {
    graph();
    supports(0, 0);
    require(an == 2592 && bn == 768 && pn == 750);
    std::cout << "supports A B P " << an << " " << bn << " " << pn << "\n";
    project(0, 0, 0, ~Avoid());
    for (int e = 0; e <= budget; ++e)
        std::cout << "edges " << e << " masks " << visits[e] << " eligible " << hits[e] << "\n";
    common_nears();
    losses(0, 0, 0, ~Single());
    std::cout << "eligible " << rows.size() << " compatible unordered pairs " << pairs << "\n"
              << "small sets " << small << " exceptional " << exceptional
              << " refinements " << refinements << "\n"
              << "verified projection at seven edits and eight-edge star\n";
}
