// Necessary weighted conditions on a triangle-free comparison, without matching.
// The fourth entry counts exactly three contacts. Positions of cost >=4 are omitted.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>

#ifdef NDEBUG
#error Assertions required
#endif

using Row = std::array<int, 4>;
int floor_at[] = {0,0,0,0,0,8,13};
constexpr int ramsey[] = {0,1,3,6,9,14,18};

int count(const Row &p, int mask=15) {
    int n = 0;
    for(int i=0; i<4; ++i) if(mask >> i & 1) n += p[i];
    return n;
}

int cheapest(const Row &p, int n) {
    int cost = 0;
    for (int i=0; i<4; ++i) {
        int t=std::min(n,p[i]);
        n -= t;
        cost += t*i;
    }
    assert(n==0);
    return cost;
}

struct Option {
    Row h;
    int size[16];
    explicit Option(Row v): h(v) {
        for(int m=0; m<16; ++m) size[m]=count(h,m);
    }
};

std::vector<Option> pool[6][16];
// Index by fixed set size, weight, then population. Store -1 for rejection.
signed char memo[6][16][14][14][18][41];

void prepare() {
    for(int s=0; s<6; ++s) for(int w=0; w<=3*s; ++w)
    for(int n=0; n<=13-s; ++n)
    for(int a=0; a<=n; ++a) for(int b=0; b<=n-a; ++b)
    for(int c=0; c<=n-a-b; ++c) {
        Row h{a,b,c,n-a-b-c};
        bool ok=true;
        for(int t=5; t<=6; ++t) if(s+n>=t && w+cheapest(h,t-s)<floor_at[t])
            ok=false;
        if(ok) pool[s][w].emplace_back(h);
    }
}

bool possible(Row p, int s, int w);

// Test all vertices of class i against the same necessary bounds. At the final
// singleton check only these tests are used, so an ambient row qualifies too.
template<typename Action>
int visit(Row p, int s, int w, int i, Action accept) {
    --p[i];
    int n=0;
    for(const Option &r : pool[s][w]) {
        if(r.size[15]+i>13) continue;
        Row rest;
        for(int j=0; j<4; ++j) rest[j]=p[j]-r.h[j];
        if(*std::min_element(rest.begin(),rest.end())>=0 && possible(rest,s+1,w+i)) {
            ++n;
            accept(r);
        }
    }
    return n;
}

bool verify(Row p, int s, int w) {
    const int n=count(p);
    for(int t=5; t<=6; ++t) if(t>s) {
        int r=ramsey[t-s];
        if(n>=r && w+cheapest(p,r)-cheapest(p,r-(t-s))<floor_at[t]) return false;
    }
    if(p[3] && !possible({p[0],p[1],p[2],0},s,w)) return false;
    int inside[16]{}, outward[16]{}, inward[16]{};
    for(int i=0; i<4; ++i) if(p[i]) {
        int least[16], most[16]{};
        std::fill_n(least,16,14);
        least[0]=0;
        if(!visit(p,s,w,i,[&](const Option &r){
            for(int m=1; m<16; ++m) {
                least[m]=std::min(least[m],r.size[m]);
                most[m]=std::max(most[m],r.size[m]);
            }
        })) return false;
        for(int m=1; m<16; ++m) {
            if(m>>i&1) {
                inside[m]+=p[i]*least[m];
                outward[m]+=p[i]*least[15-m];
            } else inward[m]+=p[i]*most[m];
        }
    }
    for(int m=1; m<16; ++m) {
        int z=count(p,m);
        if(2*inside[m]>z*z || outward[m]>inward[m]) return false;
    }
    return true;
}

bool possible(Row p, int s, int w) {
    assert(s<=6 && w<=3*s);
    if(w<floor_at[s]) return false;
    if(s==6) return true;
    assert(p[0]+p[1]<=13 && p[2]<=17 && p[3]<=40);
    auto &entry=memo[s][w][p[0]][p[1]][p[2]][p[3]];
    if(!entry) entry=verify(p,s,w)?1:-1;
    return entry>0;
}

int main() {
    prepare();
    int profiles=0, survivors=0;
    for(int a=0; a<=13; ++a) for(int b=0; a+b<=13; ++b)
    for(int c=0; a+b+c<=17; ++c) for(int d=0; d+a+b+c<=40; ++d) {
        const int other=40-a-b-c-d;
        const int clipped=b+2*c+3*d+4*other;
        if(clipped>101) continue;
        ++profiles;
        Row p={a,b,c,d};
        if(!possible(p,0,0)) continue;
        ++survivors;
        assert((p==Row{0,2,15,23}) && other==0 && clipped==101);
        int rows=visit(p,0,0,1,[](const Option &r){
            assert((r.h==Row{0,1,4,0}));
            assert(cheapest(r.h,r.size[15])<13+r.size[15]);
        });
        assert(rows==1);
    }
    assert(survivors==1);
    std::cout << profiles << " initial histograms, one survivor, single-contact row fails\n";
    return 0;
}
