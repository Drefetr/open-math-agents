// C++17. Extra group checks for two internal bare edges, see TwoBare.md.
// Same base and mask tests as Seven.cpp, using h = 13 - number of labels.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;

namespace {
using Graph = array<int,13>;
using Masks = vector<int>;
using Bits = bitset<800>;
Graph g{};
int h, target;
map<Masks, vector<Graph>> seen;
long long classes[14], visits[14][8], pairs[14], triples[14];

int sizeOf(int s) {return __builtin_popcount(unsigned(s));}
int lowBit(int s) {return __builtin_ctz(unsigned(s));}
bool independent(int s) {
    for (int t=s; t; t&=t-1)
        if (s & g[lowBit(t)]) return false;
    return true;
}

// All pruning of isomorphic copies requires an explicit permutation.
bool fresh(int n) {
    Graph tag{};
    for (int i=0; i<n; ++i) {
        tag[i] = 10000*(i<2) + 100*sizeOf(g[i]);
        for (int t=g[i]; t; t&=t-1) tag[i] += sizeOf(g[i] & g[lowBit(t)]);
    }
    Masks key(tag.begin(), tag.begin()+n);
    sort(key.begin(), key.end());
    auto& bucket = seen[key];
    for (const auto& a : bucket) {
        Graph options{}, image{};
        for (int j=0; j<n; ++j) {
            int c = 10000*(j<2) + 100*sizeOf(a[j]);
            for (int t=a[j]; t; t&=t-1) c += sizeOf(a[j] & a[lowBit(t)]);
            for (int i=0; i<n; ++i) if (tag[i]==c) options[i] |= 1<<j;
        }
        auto match = [&](auto&& self, int i, int used) -> bool {
            if (i==n) return true;
            int neighbors = 0;
            for (int t=g[i]&((1<<i)-1); t; t&=t-1)
                neighbors |= 1<<image[lowBit(t)];
            for (int t=options[i]&~used; t; t&=t-1) {
                int j=lowBit(t);
                if ((a[j]&used) != neighbors) continue;
                image[i]=j;
                if (self(self, i+1, used|(1<<j))) return true;
            }
            return false;
        };
        if (match(match, 0, 0)) return false;
    }
    bucket.push_back(g);
    ++classes[n];
    return true;
}

struct Pair {
    int a, b, cost;
    Bits open;
};

// Sum of inner degrees on Z, allowing all choices of degree-twelve vertices.
int sumCap(int n) {
    int best=0;
    for (int X=0; X<(1<<n); ++X) {
        int cap=11*n+sizeOf(X);
        int loss=0;
        for (int t=X; t; t&=t-1) {
            int i=lowBit(t);
            int a=sizeOf(X & g[i]);
            if (a>1) {loss=cap; break;}
            loss=max(loss, 3*sizeOf(g[i])+a-4);
        }
        best=max(best, cap-loss);
    }
    return best;
}

void restore(int n, const Masks& safe) {
    Graph degree{}, hits{};
    int budget=sumCap(n);
    for (int i=0; i<n; ++i) {
        degree[i]=hits[i]=sizeOf(g[i]);
        assert(degree[i]<=h);
        budget-=degree[i];
    }
    const int N=1<<n;
    vector<char> ind(N);
    for (int i=0; i<N; ++i) ind[i]=independent(i);
    Masks small, large;
    for (int x : safe) {
        if (sizeOf(x)==h-1) small.push_back(x);
        if (sizeOf(x)==h) large.push_back(x);
    }
    assert(small.size()<=800 && large.size()<=800);
    vector<Bits> freeSmall(N), freeLarge(N), missed(N);
    array<Bits,13> containing{};
    for (int i=0; i<int(small.size()); ++i)
        for (int t=small[i]; t; t&=t-1) containing[lowBit(t)].set(i);
    missed[0].set();
    for (int x=1; x<N; ++x)
        missed[x]=missed[x&(x-1)] & ~containing[lowBit(x)];
    for (int x : safe) {
        for (int i=0; i<int(small.size()); ++i)
            if (ind[x&small[i]]) freeSmall[x].set(i);
        for (int i=0; i<int(large.size()); ++i)
            if (ind[x&large[i]]) freeLarge[x].set(i);
    }
    vector<Pair> rows;
    for (int a : safe) for (int b : safe) {
        if (a>b || (freeLarge[a]&freeLarge[b]).any()) continue;
        rows.push_back({a,b,sizeOf(a)+sizeOf(b),freeSmall[a]&freeSmall[b]});
    }
    pairs[n]+=rows.size();

    // When testing a triple any two members must themselves pass the pair test.
    for (const auto& p : rows) for (int c : safe) {
        if (c<p.b || (freeLarge[c] & (freeLarge[p.a]|freeLarge[p.b])).any()) continue;
        if ((freeSmall[c] & p.open).any()) continue;
        bool ok=true;
        for (int i=0; i<n; ++i) {
            int m=((p.a>>i)&1)+((p.b>>i)&1)+((c>>i)&1);
            if (hits[i]+max(0,m-1)>h) ok=false;
        }
        triples[n]+=ok;
    }
    sort(rows.begin(), rows.end(), [](const Pair& p, const Pair& q) {
        return tie(p.cost,p.a,p.b) < tie(q.cost,q.a,q.b);
    });
    auto compatible = [&](const Pair& p, const Pair& q) {
        int cover=0;
        for (int x : {p.a,p.b}) for (int y : {q.a,q.b})
            if (ind[x&y]) cover|=x&y;
        return !(p.open & q.open & missed[cover]).any();
    };
    int need = h==6 ? 4 : 7;
    int prefix[8]{};
    auto search = [&](auto&& self, int depth, int start, int left) -> void {
        for (int i=0; i<n; ++i) if (degree[i]==12) {
            int fee=0;
            for (int t=g[i]; t; t&=t-1) fee+=max(0,degree[lowBit(t)]-8);
            if (fee>4) return;
        }
        assert(0<=depth && depth<=7 && need<=7);
        ++visits[n][depth];
        assert(depth<need);
        for (int k=start; k<int(rows.size()); ++k) {
            const Pair& p=rows[k];
            if ((need-depth)*p.cost>left) break;
            bool ok=true;
            for (int i=0; i<depth; ++i)
                if (!compatible(p, rows[prefix[i]])) {ok=false; break;}
            if (!ok) continue;
            auto update = [&](int sign) {
                for (int t=p.a|p.b; t; t&=t-1) {
                    int i=lowBit(t);
                    int both=((p.a&p.b)>>i)&1;
                    degree[i]+=sign*(1+both);
                    hits[i]+=sign*both;
                    if (degree[i]>12 || hits[i]>h) ok=false;
                }
            };
            prefix[depth]=k;
            update(1);
            if (ok) self(self, depth+1, k, left-p.cost);
            update(-1);
        }
    };
    search(search, 0, 0, budget);
}

// Delete a leaf of the graph of two bare edges, then restore it.
// We keep the other bare edge on positions 0 and 1.
void addLeaf(int n, const Masks& safe) {
    Masks large;
    for (int s : safe) if (sizeOf(s)==h) large.push_back(s);
    for (int x : safe) {
        int owners=0;
        for (int rem=x; rem; rem&=rem-1) {
            int i=lowBit(rem);
            if (!(g[i]&x)) owners |= 1<<i;
        }
        if (!owners) continue;
        for (int a : large) if (independent(x&a)) owners &= a;
        for (int t=owners; t; t&=t-1) {
            assert(n+1==target); // No two-bare base of order target+1.
            int edge=1<<lowBit(t);
            Masks ext=safe;
            for (int a : safe)
                if (!(a&edge) && independent(x&a)) ext.push_back(a|(1<<n));
            g[n]=x;
            for (int m=x; m; m&=m-1) g[lowBit(m)]|=1<<n;
            restore(n+1,ext);
            for (int m=x; m; m&=m-1) g[lowBit(m)]^=1<<n;
            g[n]=0;
        }
    }
}
void enumerate(int n, const Masks& safe) {
    assert(n<=target);
    if (!fresh(n)) return;
    if (n>=target-1) addLeaf(n,safe);
    if (n==target && h==6) restore(n,safe);
    if (n==target) return;
    // Add a vertex of maximum degree among unprotected positions.
    Masks enlarged;
    for (int neighbors : safe) {
        int d=sizeOf(neighbors);
        bool ok=true;
        for (int i=2; i<n; ++i)
            if (sizeOf(g[i])+((neighbors>>i)&1)>d) {ok=false; break;}
        if (!ok) continue;
        enlarged=safe;
        for (int s : safe) if (independent(neighbors&s)) {
            if (sizeOf(s)==h) {ok=false; break;}
            enlarged.push_back(s|(1<<n));
        }
        if (!ok) continue;
        g[n]=neighbors;
        for (int t=neighbors; t; t&=t-1) g[lowBit(t)]|=1<<n;
        enumerate(n+1, enlarged);
        for (int t=neighbors; t; t&=t-1) g[lowBit(t)]^=1<<n;
        g[n]=0;
    }
}
}

int main() {
    for (h=5; h<=6; ++h) {
        target=h==5 ? 9 : 12;
        seen.clear();
        for (int i=0; i<14; ++i) {
            classes[i]=pairs[i]=triples[i]=0;
            for (auto& v : visits[i]) v=0;
        }
        g[0]=2; g[1]=1;
        enumerate(2,{0,1,2});
        assert(!triples[target]);
        cout<<"labels "<<13-h<<" n "<<target<<" one-bare bases "
            <<classes[target-1]<<" "<<classes[target]
            <<" pairs "<<pairs[target]<<" triples "<<triples[target]
            <<" prefixes";
        for (int i=0; i<=(h==6?4:7); ++i) cout<<" "<<visits[target][i];
        cout<<endl;
    }
}
