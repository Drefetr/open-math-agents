// Independent critical-link replay. C++17, assertions required.
// From the critical_transfer directory pass the 'all' output of patterns.cpp.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>

#ifdef NDEBUG
#error "This proof requires assertions"
#endif

namespace {
using namespace std;
constexpr int M = 108;
int size_of(int x) { return __builtin_popcount(x); }
int first(int x) { assert(x); return __builtin_ctz(x); }
int bit(int x, int j) { return (x >> j) & 1; }

struct Link {
    int n, t, full, weak = 0;
    int neigh[10], inside[1024], base[1024];
    vector<int> locks;
    explicit Link(istream& in) {
        assert(in >> n && 8 <= n && n <= 10);
        full = (1<<n)-1;
        for (int i=0; i<n; ++i) {
            assert(in >> neigh[i]);
            assert(neigh[i] >= 0 && neigh[i] <= full && !bit(neigh[i],i));
        }
        for (int i=0; i<n; ++i) for (int j=0; j<i; ++j) {
            assert(bit(neigh[i],j) == bit(neigh[j],i));
            if (bit(neigh[i],j)) assert(!(neigh[i] & neigh[j]));
        }
        inside[0] = base[0] = 0;
        for (int a=1; a<=full; ++a) {
            int b = a&(a-1), g = neigh[first(a)];
            inside[a] = inside[b] + size_of(g & b);
            base[a] = base[b] + 7-size_of(g);
        }
        t = inside[full];
        for (int i=0; i<n; ++i) {
            int rest = full ^ (1<<i);
            for (int a=rest; a; a=(a-1)&rest) {
                if (inside[a] + inside[rest ^ a] <= 1) {
                    weak |= 1<<i;
                    break;
                }
            }
        }
        if (n == 8) assert(weak == full);
    }

    // Branch on link edges. At every node store the surviving spoke words.
    // A leaf with none supplies a blocked colouring. The value 1 denotes red.
    void find_locks() {
        assert(t >= 10 && t <= 16 && locks.empty());
        using Words = bitset<1024>;
        Words legal[16][2], init;
        int edges[16], k = 0;
        for (int v=0; v<=full; ++v) init.set(v);
        for (int i=0; i<n; ++i) for (int j=i+1; j<n; ++j) {
            if (!bit(neigh[i],j)) continue;
            int pair = edges[k] = (1<<i) | (1<<j);
            for (int s=0; s<=full; ++s) {
                if (pair & s) legal[k][0].set(s);
                if (pair & ~s) legal[k][1].set(s);
            }
            ++k;
        }
        assert(k == t);
        vector<int> bad;
        auto visit = [&](auto&& self, int j, int red, const Words& possible) -> void {
            if (possible.none()) {
                // Choosing blue on every remaining edge is sufficient,
                // since we will only ask for blue restrictions.
                bad.push_back(red);
            } else if (j<t) {
                self(self, j+1, red, possible & legal[j][0]);
                self(self, j+1, red | (1<<j), possible & legal[j][1]);
            }
        };
        visit(visit,0,0,init);
        for (int x=0; x<=full; ++x) {
            bool prior = false;
            for (int y:locks) if (!(y & ~x)) { prior=true; break; }
            if (prior) continue;
            int blue = 0;
            for (int j=0; j<t; ++j) if (!(edges[j] & ~x)) blue |= 1<<j;
            bool ok = true;
            for (int red:bad) if (!(blue & red)) { ok=false; break; }
            if (ok) {
                assert(size_of(x)>=3 && inside[x]>=2);
                locks.push_back(x);
            }
        }
        assert(!locks.empty());
    }
};

struct Arc {
    uint16_t key;
    uint8_t need, cap;
};
struct State {
    Arc arc[10];
    int row;
    int out;
    int degree;
};
vector<State> kept;

struct Row {
    const Link& l;
    int h, f;
    int push[1024]; // positions that must fall after these earlier deletions
    int limit[1024][2];
    int edge_type[10];
    Row(const Link& link, int heavy, int ten):l(link),h(heavy),f(ten) {
        int n=l.n, t=l.t, s=size_of(h)+size_of(f);
        assert(!(h & ~l.full) && !(f & ~h));
        int e=M-8*n+t-s, weight=2*M-192-(n-8)-s;
        int D=28+s-2*t;
        int d = n==10 ? max(4-D,e<=35?3:1) : 1;
        if (n==10) {
            assert(D>=0);
            // A ten cannot have a K3,3 with one shore consisting of tens.
            for (int a=f; a; a=(a-1)&f) if (size_of(a)==3) {
                int common=l.full;
                for (int q=a; q; q&=q-1) common &= l.neigh[first(q)];
                assert(size_of(common)<3);
            }
        }
        for (int i=0; i<n; ++i) {
            int g=l.neigh[i], a=size_of(g & ~h), b=size_of(g & (h^f)), c=size_of(g & f);
            assert(a+b+c<=5);
            int eclass=36*a+6*b+c;
            edge_type[i]=4*(216*(3*(n-8)+bit(h,i)+bit(f,i))+eclass);
        }
        // Evaluate the two omission tests once for every possible deletion set.
        for (int z=1; z<=l.full; ++z) {
            push[z] = l.full ^ h;
            for (int j=0; j<n; ++j)
                if (size_of(l.neigh[j]&z)>bit(f,j)) push[z] |= 1<<j;
            int x=l.full ^ z;
            int cz=l.base[z]+size_of(z&h)+size_of(z&f);
            int cx=l.base[x]+size_of(x&h)+size_of(x&f);
            assert(cx+cz==7*n+s-2*t);
            int nz=size_of(z), cap=-1;
            bool short_ok=false;
            for (int r=0; r<=4; ++r) {
                int T=r*r/3;
                int deg = n==10 ? max(d*r,4*r-D) : d*r;
                int P=max(0,deg-2*T);
                int L=max((d*r+1)/2,d*r-r*(r-1)/2);
                if (n==10) L=max(L,4*r-D-T);
                if (cz + P > weight + nz*r) continue;
                if (nz+r<=4) short_ok=true;
                int w=23-n-r;
                if (w<11) continue;
                if (w==11 && (size_of(x)<=4 || l.inside[x]<=3 || cx<22)) continue;
                if (8*w>2*(e-L)+cx) continue;
                cap=r;
            }
            limit[z][0]=cap;
            limit[z][1]=short_ok ? min(cap,4-nz) : -1;
        }
    }

    int closure(int area,int out) const {
        int z=out&area;
        if (!z) return 0;
        for (;;) {
            int more = area & push[z] & ~z;
            if (!more) return z;
            z |= more;
        }
    }

    void test(int serial, int out) const {
        State p{};
        p.row=serial; p.out=out; p.degree=l.n;
        for (int j=0; j<l.n; ++j) p.arc[j].cap=10;
        for (int x:l.locks) {
            int z=closure(l.full ^ x,out);
            if (!z) continue;
            int cap=limit[z][size_of(x)==3];
            if (cap<0) return;
            for (int a=z; a; a&=a-1) {
                auto& v=p.arc[first(a)].cap;
                if (v>cap) v=cap;
            }
        }
        for (int i=0; i<l.n; ++i) {
            auto& a=p.arc[i];
            a.key=edge_type[i] + 2*bit(out,i)+bit(l.weak,i);
            int area=l.full ^ (l.neigh[i] | (1<<i));
            a.need=size_of(closure(area,out));
        }
        kept.push_back(p);
    }
};

constexpr int keys=4*9*216;
int reverse_key(int key) {
    int k=key/(4*216);
    return (3*(k%3)+k/3)*4*216+key%(4*216)-key%4+(key&1)*2+(key&2)/2;
}

int main_replay(const char* path) {
    ifstream links("links19.txt"), data(path);
    assert(links && data);
    vector<Link> graph;
    graph.reserve(934);
    for (int i=0; i<934; ++i) graph.emplace_back(links);
    int id,n,t,m,f,least,total=0;
    assert(!(links>>id) && links.eof());
    while (data>>id>>n>>t>>m>>f>>least) {
        assert(0<=id && id<934 && 105<=least && least<=M);
        auto& l=graph[id];
        assert(n==l.n && t==l.t);
        if (l.locks.empty()) l.find_locks();
        Row r(l,m,f);
        int light=l.full^m;
        for (int out=light; out<=l.full; out=(out+1)|light) r.test(total,out);
        ++total;
    }
    assert(data.eof() && total==163443);
    for (int key=0; key<keys; ++key) assert(reverse_key(reverse_key(key))==key);
    for (int round=0;; ++round) {
        // Reverse offers for each relation and capacity. Before prefix union,
        // bit c in column j means that some endpoint needs j and can pay c.
        static uint16_t matrix[keys][11];
        for (auto& row:matrix) fill(row,row+11,0);
        int last=-1, rows=0, counts[3]={};
        for (const State& p:kept) {
            ++counts[p.degree-8];
            if (p.row!=last) {++rows; last=p.row;}
            for (int i=0; i<p.degree; ++i) {
                auto a=p.arc[i];
                matrix[reverse_key(a.key)][a.need] |= 1<<a.cap;
            }
        }
        cout << round << " rows " << rows << " states " << kept.size()
             << " degrees " << counts[0] << " " << counts[1] << " " << counts[2] << endl;
        if (kept.empty()) return 0;
        for (auto& row:matrix) for (int j=1; j<=10; ++j) row[j]|=row[j-1];
        auto unsupported=[](const State& p) {
            for (int i=0; i<p.degree; ++i) {
                auto a=p.arc[i];
                if (!(matrix[a.key][a.cap] >> a.need)) return true;
            }
            return false;
        };
        auto old=kept.size();
        kept.erase(remove_if(kept.begin(),kept.end(),unsupported),kept.end());
        if (kept.size()==old) return 1;
    }
}
}

int main(int argc,char** argv) {
    assert(argc==2);
    return main_replay(argv[1]);
}
