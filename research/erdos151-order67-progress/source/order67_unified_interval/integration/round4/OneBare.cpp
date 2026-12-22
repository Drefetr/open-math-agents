// Standalone order-eight, one-bare restoration check. See OneBare.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <memory>
#include <set>
#include <tuple>
#include <vector>
#ifdef NDEBUG
#error This audit requires assertions.
#endif

namespace {
using namespace std;
using Word = uint64_t;
using Base = array<int,8>;
int sizeOf(int m) { return __builtin_popcount(unsigned(m)); }
int first(int m) { return __builtin_ctz(unsigned(m)); }

bool independent(const Base& b, int m) {
    for (int a=m; a; a&=a-1) if (m & b[first(a)]) return false;
    return true;
}

bool safe(const Base& b, int m) {
    if ((m&3)==3) return false;
    for (int a=m; a; a&=a-1) if (!independent(b,m & b[first(a)])) return false;
    return true;
}

// Fix the bare pair setwise. Sort the other vertices by degree, taking the
// least adjacency word tuple over permutations within each equal-degree part.
Base canonical(const Base& b, int n) {
    Base best{}, order{0,1,2,3,4,5,6,7};
    best.fill(256);
    auto byDegree=[&](int i,int j) { return sizeOf(b[i]) < sizeOf(b[j]); };
    do {
        if (!is_sorted(order.begin()+2,order.begin()+n,byDegree)) continue;
        for (int reverse=0;reverse<2;reverse++) {
            swap(order[0],order[1]);
            Base m{};
            for (int i=0;i<n;i++) for (int j=0;j<n;j++)
                m[i] |= ((b[order[i]]>>order[j])&1)<<j;
            best=min(best,m);
        }
    } while (next_permutation(order.begin()+2,order.begin()+n));
    return best;
}

set<Base> generate() {
    set<Base> bases{{2,1}};
    for (int n=2;n<8;n++) {
        set<Base> next;
        for (const auto& b:bases) {
            vector<int> fives;
            for (int m=0;m<(1<<n);m++)
                if (sizeOf(m)==5 && safe(b,m)) fives.push_back(m);
            for (int m=0;m<(1<<n);m++) {
                if (!safe(b,m)) continue;
                if (any_of(fives.begin(),fives.end(),[&](int x){return independent(b,m&x);}))
                    continue;
                auto a=b;
                a[n]=m;
                for (int i=0;i<n;i++) if (m>>i&1) a[i]|=1<<n;
                // Reverse a maximum-degree deletion among the non-endpoints.
                bool last=true;
                for (int i=2;i<n;i++) if (sizeOf(a[i])>sizeOf(m)) last=false;
                if (last) next.insert(canonical(a,n+1));
            }
        }
        bases.swap(next);
    }
    return bases;
}

constexpr int power5(int s) {return s==0 ? 1 : 5*power5(s-1);}
constexpr int limit[]={14,13,12,10,4};
using Masks = array<int,3>;
struct Group {
    Masks m;
    int count, cost;
    Word increment, missed4;
};
struct Search {
    Base b;
    Word misses[6][256]{}, avoids[6][256]{};
    int overlap[256][256]{};
    int capacity[power5(8)];
    Word initial=0;
    vector<Group> groups;
    vector<vector<unsigned char>> memo;
    vector<int> available[9][4];
    long long visited[9]{};

    explicit Search(Base base): b(base) {}

    void masks() {
        vector<int> good;
        int sizes[6]{};
        bool ind[256];
        for (int x=0;x<256;x++) ind[x]=independent(b,x);
        for (int s=0;s<256;s++) {
            if (!safe(b,s)) continue;
            int t=sizeOf(s);
            assert(t<=5 && sizes[t]<64);
            good.push_back(s);
            Word bit=Word(1)<<sizes[t]++;
            for (int x=0;x<256;x++) {
                if (ind[s&x]) misses[t][x]|=bit;
                if (!(s&x)) avoids[t][x]|=bit;
            }
        }
        for (int x:good) for (int y:good) if (ind[x&y]) overlap[x][y]=x&y;
        for (int x:good) for (int y:good) {
            if (y<x || (misses[5][x]&misses[5][y])) continue;
            addGroup(2,{x,y,0});
            for (int z:good) {
                if (z<y || (misses[5][z]&(misses[5][x]|misses[5][y]))) continue;
                if (misses[4][x]&misses[4][y]&misses[4][z]) continue;
                addGroup(3,{x,y,z});
                // Test every fourth member, including repetition.
                for (int w:good) {
                    if (w<z || (misses[5][w]&(misses[5][x]|misses[5][y]|misses[5][z]))) continue;
                    Word a=misses[4][x], c=misses[4][y], d=misses[4][z];
                    if (misses[4][w]&((a&c)|(a&d)|(c&d))) continue;
                    assert(misses[3][x]&misses[3][y]&misses[3][z]&misses[3][w]);
                }
            }
        }
        sort(groups.begin(),groups.end(),[](const Group& x,const Group& y) {
            return tie(x.count,x.cost,x.m)<tie(y.count,y.cost,y.m);
        });
        memo.resize(groups.size());
    }

    void addGroup(int count,Masks m) {
        int cost=sizeOf(m[0])+sizeOf(m[1])+sizeOf(m[2]);
        Group g{m,count,cost,0,misses[4][m[0]]&misses[4][m[1]]};
        for (int i=0;i<8;i++) {
            int hits=0;
            for (int x:m) hits+=x>>i&1;
            int repeat=max(0,hits-1);
            if (sizeOf(b[i])+repeat>5) return;
            g.increment|=Word(hits+16*repeat)<<(8*i);
        }
        groups.push_back(g);
    }

    // Table indexed by lower bounds on the eight internal excesses.
    // An upper orthant is its corner together with the upper orthants
    // obtained by increasing one of the eight bounds by one unit.
    void budgets() {
        int fixed=0;
        for (int i=0;i<8;i++) {
            int d=sizeOf(b[i]);
            assert(d<=5);
            fixed+=d;
            initial|=Word(17*d)<<(8*i);
        }
        for (int k=power5(8)-1;k>=0;k--) {
            int best=-1, excess[8], sum=0;
            for (int i=0,t=k;i<8;i++,t/=5) {
                excess[i]=t%5;
                sum+=excess[i];
                if (excess[i]<4) best=max(best,capacity[k+power5(i)]);
            }
            if (best<0 && excess[0] && excess[1] && sum<=24) {
                bool ok=true;
                for (int i=0;i<8;i++) {
                    int used=0;
                    for (int v=b[i];v;v&=v-1) used+=excess[first(v)];
                    if (used>limit[excess[i]]) { ok=false; break; }
                }
                if (ok) best=64+sum-fixed;
            }
            capacity[k]=best;
        }
    }

    int bound(Word state) const {
        int code=0;
        for (int i=7;i>=0;i--)
            code=5*code+max(0,int(state>>(8*i)&15)-8);
        return capacity[code];
    }

    static bool over(Word s) {
        // Each byte holds a degree (low nibble) and repeat count (high).
        // At entry these are at most 12+3=15 and 5+2=7, respectively.
        if ((s+0x2020202020202020ULL)&0x8080808080808080ULL) return true;
        return ((s+0x0303030303030303ULL)^s)&0x1010101010101010ULL;
    }

    bool compatible(const Group& x,const Group& y) const {
        auto& a=x.m;
        auto& c=y.m;
        if (x.count==2 && y.count==2) {
            Word both=x.missed4&y.missed4;
            if (!both) return true;
            int cover=overlap[a[0]][c[0]]|overlap[a[0]][c[1]]
                     |overlap[a[1]][c[0]]|overlap[a[1]][c[1]];
            return !(both&avoids[4][cover]);
        }
        for (int s=1;s<(1<<x.count);s++) for (int t=1;t<(1<<y.count);t++) {
            int z=8-sizeOf(s)-sizeOf(t);
            if (z>4) continue;
            Word both=~Word(0);
            int cover=0;
            for (int i=0;i<x.count;i++) if (s>>i&1) {
                both&=misses[z][a[i]];
                for (int j=0;j<y.count;j++) if (t>>j&1) cover|=overlap[a[i]][c[j]];
            }
            for (int j=0;j<y.count;j++) if (t>>j&1) both&=misses[z][c[j]];
            if (both&avoids[z][cover]) return false;
        }
        return true;
    }

    auto& partners(int i) {
        auto& row=memo[i];
        if (row.empty()) {
            row.resize(groups.size());
            for (int j=0;j<int(groups.size());j++)
                if (groups[j].count<groups[i].count || j>=i)
                    row[j]=compatible(groups[i],groups[j]);
        }
        return row;
    }

    void extend(Word state,int pairs,int triples,int cost,int budget) {
        int left=pairs+2*triples;
        visited[left]++;
        assert(left>0);
        auto& options=available[left];
        if ((triples&&options[3].empty()) || (pairs&&options[2].empty())) return;
        auto& current=options[triples?3:2];
        int pairMin=pairs?groups[options[2].front()].cost:0;
        int count=triples?triples:pairs;
        for (int k=0;k<int(current.size());k++) {
            int i=current[k];
            auto& a=groups[i];
            int later=(count-1)*a.cost+(triples?pairs*pairMin:0);
            int spent=cost+a.cost;
            if (spent+later>budget) break;
            Word next=state+a.increment;
            if (over(next)) continue;
            int ceiling=bound(next);
            if (spent+later>ceiling) continue;
            auto& row=partners(i);
            int rem=left-(a.count-1);
            for (int s=2;s<=3;s++) {
                int n=(s==2?pairs:triples)-(a.count==s);
                if (!n) continue;
                auto& dest=available[rem][s];
                dest.clear();
                auto& src=options[s];
                int least=a.count==s?a.cost:pairMin;
                int other=s==2?max(0,triples-1)*a.cost:pairs*pairMin;
                for (int l=(a.count==s?k:0);l<int(src.size());l++) {
                    int j=src[l];
                    if (spent+other+groups[j].cost+(n-1)*least>ceiling) break;
                    if (!row[j] || over(next+groups[j].increment)) continue;
                    if (dest.empty()) least=groups[j].cost;
                    dest.push_back(j);
                }
            }
            extend(next,pairs-(a.count==2),triples-(a.count==3),spent,ceiling);
        }
    }

    void run() {
        masks();
        if (groups.empty()) return;
        budgets();
        for (int i=0;i<int(groups.size());i++) available[8][groups[i].count].push_back(i);
        for (int t=0;t<=4;t++) extend(initial,8-2*t,t,0,capacity[0]);
    }
};
}

int main() {
    auto bases=generate();
    assert(bases.size()==1348);
    long long total[9]{};
    int groups[4]{}, enabled[4]{};
    for (auto& b:bases) {
        auto p=std::make_unique<Search>(b);
        p->run();
        for (int k=2;k<=3;k++) {
            int count=std::count_if(p->groups.begin(),p->groups.end(),
                                    [k](const Group& g){return g.count==k;});
            groups[k]+=count;
            enabled[k]+=count>0;
        }
        for (int k=0;k<=8;k++) total[k]+=p->visited[k];
    }
    std::cout<<"one-bare bases "<<bases.size()<<'\n';
    for (int k=2;k<=3;k++)
        std::cout<<"size "<<k<<" groups "<<groups[k]<<" enabled "<<enabled[k]<<'\n';
    std::cout<<"visits at remaining targets 8 through 0";
    for (int k=8;k>=0;k--) std::cout<<" "<<total[k];
    std::cout<<'\n';
    assert(!total[0]);
}
