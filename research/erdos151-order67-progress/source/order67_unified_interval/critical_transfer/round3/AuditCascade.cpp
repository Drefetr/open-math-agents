// Independent order-25 replay, C++17. The input is the labelled output of
// Seeds.py. Run with seeds.txt and two *new* output paths for transitions
// and columns, then compare the files byte-for-byte with those of Cascade.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <map>
#include <sstream>
#include <string>
#include <vector>

#ifdef NDEBUG
#error This checker needs assertions
#endif
namespace {
using namespace std;
int sizeOf(int mask) { return __builtin_popcount(unsigned(mask)); }
bool has(int mask, int i) { return (mask & (1<<i)) != 0; }

struct Input {
    int d, heavy, slack, forced;
    array<int,9> adjacent{}, weak{};
    vector<int> paths;
    int universe() const { return (1<<d)-1; }
};

// Delete one position before trying all partitions of the others. Count
// monochromatic edges once each, in increasing order of the earlier index.
bool removable(const Input& a, int i) {
    int rest = a.universe() ^ (1<<i);
    for (int color=0; color<=rest; ++color) if (!has(color,i)) {
        int cost=0;
        for (int v=0; v<a.d && cost<2; ++v) if (v!=i) {
            int same = has(color,v) ? color : rest^color;
            cost += sizeOf((a.adjacent[v] & same) >> (v+1));
        }
        if (cost<=1) return true;
    }
    return false;
}
vector<Input> parse(istream& in) {
    vector<Input> out;
    string line;
    while (getline(in,line)) {
        istringstream record(line);
        Input a{};
        record >> a.d;
        assert(a.d==8 || a.d==9);
        for (int i=0; i<a.d; ++i) record >> a.adjacent[i];
        int count;
        record >> a.heavy >> a.slack >> a.forced >> count;
        assert(record && count>=0 && a.slack>=0);
        assert(!(a.heavy & ~a.universe()) && !(a.forced & ~a.heavy));
        for (int i=0; i<a.d; ++i) {
            int g=a.adjacent[i];
            assert(!(g & ~a.universe()) && !has(g,i) && sizeOf(g)>=2 && sizeOf(g)<=a.d-4);
            for (int j=0; j<a.d; ++j) {
                assert(has(g,j)==has(a.adjacent[j],i));
                if (has(g,j)) assert(!(a.adjacent[j]&g));
            }
            a.weak[i]=removable(a,i);
        }
        for (int j=0; j<count; ++j) {
            int path, degreeSum=0;
            record >> path;
            assert(record && !(path & ~a.universe()) && sizeOf(path)==3);
            for (int v=0; v<a.d; ++v) if (has(path,v)) degreeSum+=sizeOf(path&a.adjacent[v]);
            assert(degreeSum==4);
            a.paths.push_back(path);
        }
        string tail;
        assert(!(record >> tail));
        out.push_back(a);
    }
    assert(in.eof() && out.size()==6591);
    return out;
}

// Restrict to eights and nines. Losing a single position loses its whole
// component. Components meeting the light class are already lost.
struct Components {
    int lost=0;
    array<int,9> part{};
    Components(const Input& a, int remaining) {
        while (remaining) {
            int group=0, todo=remaining & -remaining;
            while (todo) {
                int v=__builtin_ctz(unsigned(todo));
                group |= 1<<v;
                todo=(todo | (a.adjacent[v] & remaining)) & ~group;
            }
            remaining ^= group;
            if (group & ~a.heavy) lost |= group;
            for (int v=0; v<a.d; ++v) if (has(group,v)) part[v]=group;
        }
    }
};

// Try every count of omitted residual positions. For 0<=r<=4, the
// positive part of r-2 floor(r^2/3) is the indicator of r=1.
int allowance(const Input& a, int weight, int deleted) {
    int contacts=0, z=sizeOf(deleted);
    if (!z) return 9;
    for (int i=0; i<a.d; ++i) if (has(deleted,i))
        contacts += (has(a.heavy,i) ? 8 : 7)-sizeOf(a.adjacent[i]);
    int largest=-1;
    for (int r=0; r+z<=4; ++r)
        if (contacts + (r==1) <= weight + r*z) largest=r;
    return largest;
}

// A single word records exact (need,cap) pairs at a fixed endpoint label.
// Needs are 0..8. Caps are 0..3 or unrestricted (9). A failed forced
// omission has no offer and accepts no reverse offer.
using Word=uint64_t;
constexpr int invalid=54;
struct PairMasks {
    array<Word,55> give{}, accept{};
    PairMasks() {
        for (int i=0; i<invalid; ++i) {
            give[i]=Word(1)<<i;
            for (int j=0; j<invalid; ++j) {
                if ((i%6==5 || j/6<=i%6) && (j%6==5 || i/6<=j%6))
                    accept[i] |= Word(1)<<j;
            }
        }
    }
} const pairs;
uint8_t pairID(int need, int cap) {
    assert(need>=0 && need<=8 && ((cap>=-1 && cap<=4) || cap==9));
    return cap<0 ? invalid : 6*need + (cap==9 ? 5 : cap);
}

struct Incidence {
    uint16_t direct[2], reverse[2];
    uint8_t signature[2];
};
struct Candidate {
    int d, h, k, p, slack, count;
    array<Incidence,9> edges;
};
bool makeCandidate(const Input& a, int large, int weight, Candidate& row) {
    int small=a.universe() ^ large;
    int nines=small & a.heavy;
    array<int,9> base, forced;
    base.fill(9);
    forced.fill(9);
    for (int path:a.paths) {
        Components c(a,small & ~path);
        int r=allowance(a,weight,c.lost);
        if (r<0) return false;
        for (int i=0; i<a.d; ++i) {
            if (has(c.lost,i)) base[i]=min(base[i],r);
            else if (has(nines,i) && c.part[i]) {
                int alternative=allowance(a,weight,c.lost | c.part[i]);
                forced[i]=min(forced[i],alternative);
            }
        }
    }
    row={a.d,sizeOf(a.heavy),sizeOf(large),0,a.slack,0,{}};
    for (int i=0; i<a.d; ++i) {
        int g=a.adjacent[i];
        if (has(large,i)) {
            if (a.d==8 && sizeOf(g)==4 && !(g&a.heavy)) ++row.p;
            continue;
        }
        int outside=small & ~g & ~(1<<i);
        int need=sizeOf(Components(a,outside).lost);
        Incidence& e=row.edges[row.count++];
        // Encode the common set by its total, heavy and large counts.
        int common=(sizeOf(g)*6+sizeOf(g&a.heavy))*6+sizeOf(g&large);
        int here=2*(a.d-8)+a.weak[i];
        for (int w=0; w<2; ++w) {
            int there=2*int(has(nines,i))+w;
            e.direct[w]=16*common+4*here+there;
            e.reverse[w]=16*common+4*there+here;
            e.signature[w]=pairID(need,w ? min(base[i],forced[i]) : base[i]);
        }
    }
    return true;
}

struct Counts { long long before=0, missing=0, incompatible=0, absent=0; };
void print(ostream& out, int M, const string& name, Counts c) {
    long long after=c.before-c.missing-c.incompatible-c.absent;
    out<<M<<','<<name<<','<<c.before<<','<<c.missing<<','<<c.incompatible
       <<','<<c.absent<<','<<after<<'\n';
}

// Evaluate a population independently, using a fresh table on each wave.
// A row fails on the first unsupported small neighbour in vertex order.
vector<Counts> auditPopulation(const vector<Candidate>& rows, int a, int b,
                               int M, ostream& columns) {
    vector<int> live;
    for (int i=0; i<int(rows.size()); ++i) {
        const auto& x=rows[i];
        if (x.d-x.h+(x.d==8)<=a && x.h-x.k+(x.d==9)<=b && x.k<=25-a-b)
            live.push_back(i);
    }
    vector<Counts> history;
    while (true) {
        array<Word,16*216> table{};
        for (int id:live) {
            const auto& x=rows[id];
            for (int j=0; j<x.count; ++j) {
                const auto& e=x.edges[j];
                for (int w=0; w<2; ++w) table[e.direct[w]] |= pairs.give[e.signature[w]];
            }
        }
        Counts local{};
        local.before=live.size();
        size_t kept=0;
        for (int id:live) {
            const auto& x=rows[id];
            bool ok=true;
            for (int j=0; j<x.count; ++j) {
                const auto& e=x.edges[j];
                Word first=table[e.reverse[0]], second=table[e.reverse[1]];
                if ((first & pairs.accept[e.signature[0]]) ||
                    (second & pairs.accept[e.signature[1]])) continue;
                if (first || second) ++local.incompatible;
                else ++local.missing;
                ok=false;
                break;
            }
            if (ok) live[kept++]=id;
        }
        live.resize(kept);
        history.push_back(local);
        if (local.before==static_cast<long long>(kept)) break;
    }
    map<array<int,4>,int> best;
    for (int id:live) {
        const auto& x=rows[id];
        auto key=array<int,4>{x.d,x.h,x.k,x.p};
        auto [entry,added]=best.emplace(key,x.slack);
        if (!added && entry->second>x.slack) entry->second=x.slack;
    }
    for (auto& [key,slack]:best) {
        columns<<M<<','<<a<<','<<b;
        for (int v:key) columns<<','<<v;
        columns<<','<<slack<<'\n';
    }
    return history;
}

void audit(const vector<Input>& seeds, int M, ostream& stats, ostream& columns) {
    int E=2*M-200;
    Counts local{};
    vector<Candidate> rows;
    rows.reserve(210000);
    for (auto& a:seeds) {
        // Deliberately use numeric mask order, including the empty label.
        for (int large=0; large<=a.universe(); ++large) {
            if ((large & ~a.heavy) || (a.forced & ~large)) continue;
            ++local.before;
            int minimum=sizeOf(large)+sizeOf(a.heavy);
            int weight=E-(a.d-8)-minimum;
            if (minimum> (a.d==8 ? 14 : 13) || weight<0) {
                ++local.missing;
                continue;
            }
            Candidate row;
            if (!makeCandidate(a,large,weight,row)) {
                ++local.incompatible;
                continue;
            }
            int slots=24-a.d;
            // Each large position can use two units above its lower bound.
            // Other positions outside the closed link can use zero to four.
            if (weight>4*slots+2*sizeOf(large)) ++local.absent;
            else rows.push_back(row);
        }
    }
    print(stats,M,"local",local);
    vector<vector<Counts>> histories;
    size_t waves=0;
    for (int a=0; a<=25; ++a) for (int b=0; b<=25-a; ++b) {
        int large=25-a-b;
        if (E-b<2*large || E-b>4*large) continue;
        histories.push_back(auditPopulation(rows,a,b,M,columns));
        waves=max(waves,histories.back().size());
    }
    // For a population that stabilised earlier, repeat its final, unchanged
    // counts until the last population stabilises.
    for (size_t i=0; i<waves; ++i) {
        Counts total{};
        for (const auto& history:histories) {
            auto c=history[min(i,history.size()-1)];
            total.before+=c.before;
            total.missing+=c.missing;
            total.incompatible+=c.incompatible;
        }
        print(stats,M,to_string(i+1),total);
    }
}
} // namespace

int main(int argc, char** argv) {
    assert(argc==4);
    std::ifstream in(argv[1]);
    std::ofstream stats(argv[2]), columns(argv[3]);
    assert(in && stats && columns);
    auto seeds=parse(in);
    stats<<"M,round,enter,coverage_or_missing,path_or_cap,multiplicity,remain\n";
    columns<<"M,d8,d9,d,h,k,p,slack\n";
    for (int M=108; M<=113; ++M) audit(seeds,M,stats,columns);
    assert(stats && columns);
}
