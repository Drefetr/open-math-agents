// Adapted from active_contacts/round3/Weighted.cpp. Clip costs at four.
#include <cstdlib>
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>

#ifdef NDEBUG
#error Enable assertions.
#endif

using namespace std;
using Profile = array<int, 4>;
constexpr int ramsey[] = {0,1,3,6,9,14,18,23,28};
int floorWeight[9]{};
signed char memo[8][22][14][18][28][43];

struct Neighbours {
    Profile h;
    int count[16]{};
    explicit Neighbours(Profile p) : h(p) {
        for (int mask=0; mask<16; ++mask)
            for (int i=0; i<4; ++i)
                if (mask & (1<<i)) count[mask] += h[i];
    }
};
vector<Neighbours> choices[8][22][4];

int sizeOf(Profile p) { return p[0]+p[1]+p[2]+p[3]; }

// The neighbourhood is independent. Test all smallest-weight prefixes.
bool permits(Profile h, int s, int w) {
    for (int i=0; i<4; ++i) for (int z=0; z<h[i] && s<8; ++z) {
        w += i;
        if (w < floorWeight[++s]) return false;
    }
    return true;
}

void prepare() {
    for (int s=0; s<8; ++s) for (int w=0; w<=3*s; ++w)
    for (int a=0; a<=13; ++a) for (int b=0; b<=13-a; ++b)
    for (int c=0; c<=13-a-b; ++c) for (int d=0; d<=13-a-b-c; ++d) {
        Profile h{a,b,c,d};
        if (sizeOf(h)+s>13 || !permits(h,0,0)|| !permits(h,s,w)) continue;
        for (int i=0; i<4; ++i)
            if (sizeOf(h)+i<=13) choices[s][w][i].emplace_back(h);
    }
}

bool possible(Profile p, int s, int w);

// p is any induced population missing a fixed independent s-set of weight w.
bool test(Profile p, int s, int w) {
    if (w<floorWeight[s]) return false;
    int n=sizeOf(p);
    if (!n) return true;
    for (int k=1; k<=8-s && ramsey[k]<=n; ++k) {
        // The k most expensive among the ramsey[k] cheapest vertices.
        int offset=0, weight=w;
        for (int i=0; i<4; ++i) {
            int overlap=min(ramsey[k],offset+p[i])-max(offset,ramsey[k]-k);
            weight += i*max(0,overlap);
            offset += p[i];
        }
        if (weight<floorWeight[s+k]) return false;
    }
    if (p[3] && !possible({p[0],p[1],p[2],0},s,w)) return false;
    vector<const Neighbours*> possibleRows[4];
    int gap[16]{};
    for (int i=0; i<4; ++i) if (p[i]) {
        Profile q=p;
        --q[i];
        for (const auto& row : choices[s][w][i]) {
            Profile g;
            for (int j=0; j<4; ++j) g[j]=q[j]-row.h[j];
            if (*min_element(g.begin(),g.end())<0 || !possible(g,s+1,w+i)) continue;
            possibleRows[i].push_back(&row);
        }
        if (possibleRows[i].empty()) return false;
    }
    // Adjacent roots have disjoint neighbourhoods.
    bool changed=true;
    while (changed) {
        changed=false;
        for(int i=0;i<4;++i) if(p[i]) {
            auto& pool=possibleRows[i];
            for(size_t u=0;u<pool.size();) {
                const auto& h=pool[u]->h;
                bool ok=true;
                for(int j=0;j<4;++j) if(h[j]) {
                    bool found=false;
                    for(auto candidate:possibleRows[j]) {
                        const auto& r=candidate->h;
                        if(!r[i])continue;
                        if(h[0]+r[0]<=p[0] && h[1]+r[1]<=p[1] &&
                           h[2]+r[2]<=p[2] && h[3]+r[3]<=p[3]) {
                            found=true;
                            break;
                        }
                    }
                    if(!found){ok=false;break;}
                }
                if(ok)++u;
                else { pool[u]=pool.back();pool.pop_back();changed=true; }
            }
            if(pool.empty())return false;
        }
    }
    int twice[16]{};
    Neighbours pop(p);
    for(int i=0;i<4;++i) if(p[i]) {
        int low[16], high[16];
        fill_n(low,16,100);
        fill_n(high,16,-1);
        for(auto ptr:possibleRows[i]) {
            const auto& row=*ptr;
            for (int m=0; m<16; ++m) {
                low[m]=min(low[m],row.count[m]);
                high[m]=max(high[m],row.count[m]);
            }
        }
        for(int m=1;m<16;++m) if(m&(1<<i)) {
            twice[m]+=low[m]*p[i];
            if(twice[m]>pop.count[m]*pop.count[m]/2) return false;
        }
        for (int m=1; m<15; ++m)
            gap[m]+=p[i]*((m & (1<<i)) ? low[15^m] : -high[m]);
    }
    return *max_element(gap,gap+16)<=0;
}

bool possible(Profile p, int s, int w) {
    if (s==8) return w>=floorWeight[8];
    assert(0<=s && s<8 && 0<=w && w<=3*s);
    assert(p[0]+p[1]<=13 && p[2]<=27 && p[3]<=42);
    signed char& result=memo[s][w][p[0]][p[1]][p[2]][p[3]];
    if (!result) result=test(p,s,w) ? 1 : -1;
    return result>0;
}

int main(int argc, char** argv) {
    assert(argc==7);
    int n=atoi(argv[1]);
    for (int i=4; i<=8; ++i) floorWeight[i]=atoi(argv[i-2]);
    assert(n<=40 && floorWeight[5]>5 && floorWeight[8]>16);
    prepare();
    vector<int> best(n+1,1000);
    // Keep the whole profile of costs 0..3. An actual induced subprofile
    // must also pass. Enumerate the threes until one fails.
    for (int a=0; a<=13; ++a) for (int b=0; b<=13-a; ++b)
    for (int c=0; c<=27-a-b; ++c) for (int d=0; d<=n-a-b-c; ++d) {
        if (!possible({a,b,c,d},0,0)) break;
        int t=a+b+c+d;
        best[t]=min(best[t],b+2*c+3*d);
    }
    for (int i=0; i<=n; ++i) {
        if (i) best[i]=min(best[i],best[i-1]+4);
        cout<<best[i]<<(i==n?'\n':' ');
    }
}
