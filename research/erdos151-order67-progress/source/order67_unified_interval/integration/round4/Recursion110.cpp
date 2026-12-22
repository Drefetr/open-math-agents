// Standalone audit of the H=42, e=20 exterior comparison, B=2 or B=3.
// Run once per B. Output uses the format of hall/edge110/Weights110.cpp.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <vector>

#ifdef NDEBUG
#error Enable assertions
#endif

namespace {
using Counts = std::array<int, 4>; // indexed by deficit 3 - k
using Domains = std::array<std::vector<Counts>, 4>;
constexpr int need[] = {0,1,3,6,9,14,18,23,28};
std::array<int,9> cap;             // maximum total deficit for a safe set

constexpr int rank4(int n) { return n*(n+1)*(n+2)*(n+3)/24; }
int index(Counts p) {
    // Stars and bars rank by nested partial sums.
    int a = p[3], b = a+p[2], c = b+p[1];
    return rank4(c+p[0]) + c*(c+1)*(c+2)/6 + b*(b+1)/2 + a;
}
constexpr int offset(int s) { return s*(3*s-1)/2; }
signed char cache[offset(8)][rank4(43)]{};

bool fits(Counts h, Counts p) {
    for (int i=0; i<4; ++i) if (h[i]>p[i]) return false;
    return true;
}

// Check simultaneous support by parallel deletion. For each ordered pair
// of classes only componentwise minimal supporting rows need be queried.
bool supported(Counts p, Domains &rows) {
    while (true) {
        Domains partners[4];
        for (int j=0; j<4; ++j) for (auto h:rows[j])
            for (int i=0; i<4; ++i) if (h[i]) {
                auto &pool = partners[i][j];
                if (std::none_of(pool.begin(),pool.end(),[&](Counts g){return fits(g,h);}))
                    pool.push_back(h);
            }
        bool erased=false;
        for (int i=0; i<4; ++i) if (p[i]) {
            auto missing = [&](Counts h) {
                Counts free = p;
                for (int j=0; j<4; ++j) free[j]-=h[j];
                for (int j=0; j<4; ++j) if (h[j]) {
                    const auto &pool=partners[i][j];
                    if (std::none_of(pool.begin(),pool.end(),[&](Counts g){return fits(g,free);}))
                        return true;
                }
                return false;
            };
            auto &v=rows[i];
            auto end = std::remove_if(v.begin(),v.end(),missing);
            erased |= end!=v.end();
            v.erase(end,v.end());
            if (v.empty()) return false;
        }
        if (!erased) return true;
    }
}

bool cuts(Counts p, const Domains &rows) {
    // Each subset gives a bound on twice its edge count, and an interval
    // for the number of edges from that side to its complement.
    int lo[16]{}, hi[16]{};
    for (int side=1; side<=15; ++side) {
        int m=0, inside=0;
        for (int i=0; i<4; ++i) if (p[i] && (side>>i&1)) {
            int minIn=14, minOut=14, maxOut=0;
            for (auto h:rows[i]) {
                int a=0,b=0;
                for (int j=0; j<4; ++j) ((side>>j&1) ? a : b)+=h[j];
                minIn=std::min(minIn,a);
                minOut=std::min(minOut,b);
                maxOut=std::max(maxOut,b);
            }
            m+=p[i];
            inside+=p[i]*minIn;
            lo[side]+=p[i]*minOut;
            hi[side]+=p[i]*maxOut;
        }
        if (2*inside>m*m) return false;
    }
    for (int side=1; side<=7; ++side) {
        int other=15-side;
        if (std::max(lo[side],lo[other])>std::min(hi[side],hi[other])) return false;
    }
    return true;
}

bool accepts(Counts p, int s, int delta);

bool solve(Counts p, int s, int delta) {
    // List all deficits in decreasing order. Among the first need[t]
    // vertices every t-set has at least the sum of the last t deficits.
    int prefix[43]{}, n=0;
    for (int d=3; d>=0; --d) for (int i=0; i<p[d]; ++i) {
        prefix[n+1]=prefix[n]+d;
        ++n;
    }
    if (!n) return true;
    for (int t=1; t<=8-s && need[t]<=n; ++t)
        if (delta+prefix[need[t]]-prefix[need[t]-t]>cap[s+t]) return false;

    if (p[0]) {
        Counts cheap=p;
        cheap[0]=0;
        if (!accepts(cheap,s,delta)) return false;
    }
    Domains rows;
    for (int d=3; d>=0; --d) if (p[d]) {
        Counts left=p, h{};
        --left[d];
        const int bound=std::min(13-s,10+d);
        // Grow a neighbourhood inside the available vertices, trying the
        // largest deficits first. Check every prefix of size at most 8-s.
        auto grow = [&](auto &&self, int j, int used, int sum) -> void {
            int limit=std::min(left[j],bound-used);
            for (int q=0; q<=limit; ++q) {
                int size=s+used+q;
                int combined=sum+j*q;
                if (size<=8 && combined>cap[size]) break;
                h[j]=q;
                left[j]-=q;
                if (j) self(self,j-1,used+q,combined);
                else if (accepts(left,s+1,delta+d)) rows[d].push_back(h);
                left[j]+=q;
            }
        };
        grow(grow,3,0,delta);
        if (rows[d].empty()) return false;
    }
    return supported(p,rows) && cuts(p,rows);
}

bool accepts(Counts p, int s, int delta) {
    if (delta>cap[s]) return false;
    if (s==8) return true;
    auto &ans=cache[offset(s)+delta][index(p)];
    if (!ans) ans=solve(p,s,delta) ? 1 : -1;
    return ans>0;
}
} // namespace

int main(int argc, char **argv) {
    assert(argc==3);
    int B=std::atoi(argv[1]), target=std::atoi(argv[2]);
    assert(B==2 || B==3);
    cap = B==2 ? std::array<int,9>{0,3,6,9,12,9,7,7,6}
               : std::array<int,9>{0,3,6,9,12,11,8,10,7};
    std::vector<Counts> pass;
    int count=0, scored=0;
    // All weak compositions of 42 into five classes, with no initial
    // small-class bounds. Check the memo rank bijection simultaneously.
    for (int n=0; n<=42; ++n) for (int a=0; a<=n; ++a)
    for (int b=0; b<=a; ++b) for (int c=0; c<=b; ++c) {
        Counts p{n-a,a-b,b-c,c};
        assert(index(p)==count++);
        int H=4*42-(n+a+b+c);
        if (H>target) continue;
        ++scored;
        if (!accepts(p,0,0)) continue;
        assert(c<=13 && b<=17 && a<=27);
        pass.push_back({p[3],p[2],p[1],p[0]});
    }
    assert(count==rank4(43));
    std::sort(pass.begin(),pass.end());
    std::array<int,7> kept{}, maxJ{};
    maxJ.fill(-1);
    for (auto [a,b,c,d]:pass) {
        int L=42-a-b-c-d, H=b+2*c+3*d+4*L;
        if (target==105-2*B) {
            assert(H<=target && L+target-H<=(B==2 ? 1 : 6));
            if (a+b+c!=27 || a+b<6) {
                for (int u=0; u<=target-H; ++u) {
                    int R=target-u-H;
                    if (R && !L) continue;
                    ++kept[u];
                    maxJ[u]=std::max(maxJ[u],L+R);
                }
            }
        }
        std::cout<<"H "<<H<<' '<<a<<' '<<b<<' '<<c<<' '<<d<<' '<<L<<'\n';
    }
    if (B==2 && target==101) {
        assert(scored==121598 && pass.size()==9);
        assert((kept==std::array<int,7>{6,3,0,0,0,0,0}));
        assert((maxJ==std::array<int,7>{1,0,-1,-1,-1,-1,-1}));
    }
    if (B==3 && target==99) {
        assert(scored==117527 && pass.size()==313);
        assert((kept==std::array<int,7>{228,130,62,28,8,2,0}));
        assert((maxJ==std::array<int,7>{5,4,3,2,1,0,-1}));
    }
}
