// Positive witnesses for Equality.md. Compile with C++20, run beside Small.graph6.txt.
// Both searches must finish at every rank. No stored search output is read.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;
using Steps = std::vector<int>;

void require(bool condition) {
    if (!condition) throw std::runtime_error("witness verification failed");
}

struct Set {
    std::array<Word, 3> w{};
    void put(int i) { w[i/64] |= Word{1} << (i%64); }
    void erase(int i) { w[i/64] &= ~(Word{1} << (i%64)); }
    bool has(int i) const { return (w[i/64] >> (i%64)) & 1; }
    bool any() const { return w[0] || w[1] || w[2]; }
    int count() const {
        return std::popcount(w[0]) + std::popcount(w[1]) + std::popcount(w[2]);
    }
    int first() const {
        for (int i=0; i<3; ++i)
            if (w[i]) return 64*i + std::countr_zero(w[i]);
        throw std::logic_error("empty set");
    }
    int last() const {
        for (int i=2; i>=0; --i)
            if (w[i]) return 64*i + 63 - std::countl_zero(w[i]);
        throw std::logic_error("empty set");
    }
    Set operator&(const Set& rhs) const {
        return {{w[0]&rhs.w[0], w[1]&rhs.w[1], w[2]&rhs.w[2]}};
    }
    Set operator-(const Set& rhs) const {
        return {{w[0]&~rhs.w[0], w[1]&~rhs.w[1], w[2]&~rhs.w[2]}};
    }
    bool operator==(const Set&) const = default;
};
using Graph = std::vector<Set>;

// Exchange at a minimum-degree point, or use at least two of its neighbours.
bool by_vertex(const Graph& G, Set s, int need, Word& calls) {
    ++calls;
    if (need <= 0) return true;
    if (s.count() < need) return false;
    int best = 193, v = -1;
    for (Set it=s; it.any();) {
        int i=it.first();
        it.erase(i);
        int d=(G[i]&s).count();
        if (d < best) {
            v=i;
            best=d;
            if (!d) break;
        }
    }
    if (s.count() < need+best) return false;
    s.erase(v);
    if (by_vertex(G, s-G[v], need-1, calls)) return true;
    for (Set near=s&G[v]; near.any();) {
        int i=near.first();
        near.erase(i);
        s.erase(i); // i is the first selected neighbour
        for (Set rest=near-G[i]; rest.any();) {
            int j=rest.first();
            rest.erase(j);
            Set available=s-G[i]-G[j];
            available.erase(j);
            if (by_vertex(G, available, need-2, calls)) return true;
        }
    }
    return false;
}

// Cover by cliques, branch on the last selected point in the cover order.
bool by_cliques(const Graph& G, Set s, int need, Word& calls) {
    ++calls;
    if (need == 0) return true;
    if (s.count() < need) return false;
    int blocks=0, len=0;
    int branch[192];
    for (Set left=s; left.any();) {
        ++blocks;
        for (Set clique=left; clique.any();) {
            int i=clique.last();
            left.erase(i);
            clique=(clique & left) & G[i];
            if (blocks >= need) branch[len++]=i;
        }
    }
    while (len) {
        int i=branch[--len];
        s.erase(i);
        if (by_cliques(G, s-G[i], need-1, calls)) return true;
    }
    return false;
}

void verify(int k, const Graph& G, const Graph& H, bool cyclic) {
    const int n=int(G.size());
    require(G==H && n<=192 && k>1 && k<n);
    Set all;
    int edges=0;
    for (int i=0; i<n; ++i) {
        all.put(i);
        require(!G[i].has(i));
        for (int j=0; j<n; ++j) {
            require(G[i].has(j)==G[j].has(i));
            if (G[i].has(j)) {
                require(!(G[i]&G[j]).any());
                edges += i<j;
            }
            if (cyclic) require(H[i].has(j)==H[0].has((j+n-i)%n));
        }
    }
    Word a=0, b=0;
    if (!cyclic) {
        require(!by_vertex(G, all, k+1, a));
        require(!by_cliques(H, all, k+1, b));
    } else {
        Set other=all-G[0];
        other.erase(0);
        require(!by_vertex(G, other, k, a));
        // Independently rotate a shortest clockwise gap to [0,g].
        for (int g=1; g<=n/(k+1); ++g) {
            if (H[0].has(g)) continue;
            Graph forbidden=H;
            for (int i=0; i<n; ++i)
                for (int d=1; d<g; ++d) {
                    forbidden[i].put((i+d)%n);
                    forbidden[i].put((i+n-d)%n);
                }
            Set tail=all-forbidden[0]-forbidden[g];
            tail.erase(0);
            tail.erase(g);
            require(!by_cliques(forbidden, tail, k-1, b));
        }
    }
    require(a && b);
    std::cout << k << " " << n << " " << edges << " " << a << " " << b << std::endl;
}

void connect(Graph& G, int i, int j) {
    G[i].put(j);
    G[j].put(i);
}

// The original check.py witness, expanded from both layer and difference rules.
void layers() {
    Graph G(58), H(58);
    for (int i=0; i<29; ++i) {
        for (int d : {4,6,7,9}) connect(G,i,(i+d)%29);
        for (int d : {4,6,13,14}) connect(G,i+29,29+(i+d)%29);
        for (int d : {0,2,3,5}) connect(G,i,29+(i+d)%29);
    }
    for (int i=0; i<58; ++i) for (int j=i+1; j<58; ++j) {
        int d=(j-i)%29;
        if (i<29 && j>=29) {
            if (d==0 || d==2 || d==3 || d==5) connect(H,i,j);
        } else {
            d=std::min(d,29-d);
            if (d==4 || d==6 || (i<29 ? (d==7 || d==9) : (d==13 || d==14)))
                connect(H,i,j);
        }
    }
    verify(12,G,H,false);
}

// These three graph6 records all have an 18-bit order field.
void small(int k, int n, const std::string& line) {
    int pairs=n*(n-1)/2;
    require(int(line.size())==4+(pairs+5)/6 && line[0]=='~');
    for (int c : line) require(63<=c && c<=126);
    require((line[1]-63)*4096+(line[2]-63)*64+line[3]-63==n);
    std::vector<int> bits;
    for (int c : line.substr(4))
        for (int j=5; j>=0; --j) bits.push_back(((c-63)>>j)&1);
    for (int h=pairs; h<int(bits.size()); ++h) require(!bits[h]);
    Graph G(n), H(n);
    int pos=0;
    for (int j=1; j<n; ++j) for (int i=0; i<j; ++i)
        if (bits[pos++]) connect(G,i,j);
    for (int i=0; i<n; ++i) for (int j=0; j<n; ++j) if (i!=j) {
        int m=std::max(i,j);
        int t=m*(m-1)/2+std::min(i,j);
        if ((line[4+t/6]-63) & (32>>(t%6))) H[i].put(j);
    }
    verify(k,G,H,false);
}

void circulant(int k, int n, const Steps& steps) {
    require(n<=192);
    Graph G(n), H(n);
    for (int d : steps) {
        require(0<d && 2*d<=n);
        for (int i=0; i<n; ++i) connect(G,i,(i+d)%n);
    }
    for (int i=0; i<n; ++i) for (int j=0; j<n; ++j) {
        int d=std::min((i+n-j)%n,(j+n-i)%n);
        if (std::find(steps.begin(),steps.end(),d)!=steps.end()) H[i].put(j);
    }
    verify(k,G,H,true);
}

int main() {
    std::cout << "rank order edges vertex_calls clique_calls\n";
    layers();
    std::ifstream input("Small.graph6.txt");
    std::string line;
    int k=13;
    for (int n : {66,73,81}) {
        require(bool(input>>line));
        small(k++,n,line);
    }
    require(!(input>>line));
    circulant(16,91,{1,4,10,15,23,28,37,42});
    circulant(17,97,{1,5,13,22,29,33,41,47});
    circulant(18,105,{1,4,6,21,23,38,40,49,51});
    circulant(20,121,{1,3,9,17,25,27,32,40,46,51});
    circulant(23,142,{1,3,5,7,15,28,34,36,45,47,58,71});
    circulant(26,171,{1,3,8,18,30,42,49,56,58,65,69,75,81});
}
