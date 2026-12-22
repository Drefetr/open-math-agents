// Enumerate isomorphism representatives of maximal triangle-free graphs.
#include <algorithm>
#include <array>
#include <map>
#include <vector>
#include <cstdint>
#include <iostream>
#include <cassert>
#include <set>
using namespace std;
using bits = unsigned;
using G = array<bits,13>;
using Key = array<uint64_t,13>;
int card(bits x) {return __builtin_popcount(x);}
#define FOR(i, n) for(int i=0;i<(n);++i)
int pos(bits x) {return __builtin_ctz(x);}
bits bit(int x) {return 1u<<x;}
int n;
bits full;
bool valid(const G& graph) {
    FOR(i,n){
        bits W=graph[i],U=W|bit(i);
        for(bits x=W;x;x&=x-1) {
            bits R=graph[pos(x)];
            assert((R&bit(i)) && !(R&W));
            U|=R;
        }
        if(U!=full)return false;
    }
    return true;
}
Key key(const G& graph) {
    Key K{};
    FOR(i,n){
        for(bits x=graph[i];x;x&=x-1)
            K[i]+=uint64_t(1)<<(4*card(graph[pos(x)]));
    }
    return K;
}
bool same(const G& g, const G& f, const Key& K, const Key& L) {
    G domain{};
    FOR(i,n) FOR(j,n) if(K[i]==L[j])domain[i]|=bit(j);
    auto solve=[&](auto& self, const G& D, bits S)->bool {
        if(!S)return true;
        int a=pos(S);
        for(bits x=S;x;x&=x-1)if(card(D[pos(x)])<card(D[a]))a=pos(x);
        S-=bit(a);
        for(bits x=D[a];x;x&=x-1){
            int b=pos(x);
            G E=D;
            bool good=true;
            for(bits y=S;y;y&=y-1){
                int c=pos(y);
                E[c]&=(g[a]&bit(c))?f[b]:(full^f[b]^bit(b));
                if(!E[c]) {good=false;break;}
            }
            if(good && self(self,E,S))return true;
        }
        return false;
    };
    return solve(solve,domain,full);
}
// Row format n, independence, r, slack from rank, then n values u.
// The first r entries concern critical-union positions. Each block is sorted.
set<vector<int>> signatures;
void emit(const G& g){
    int e[8192]={};
    int alpha=0;
    G u{};
    FOR(i,n)u[i]=n-1-card(g[i]);
    for(bits x=1;x<=full;x++){
        e[x]=e[x&(x-1)]+card(x&g[pos(x)]);
        if(e[x]==0)alpha=max(alpha,card(x));
    }
    for(bits s=0;s<=full;s++){
        int r=card(s);
        if(s) {
            if(r<8 || e[s]<max(10,r))continue;
            bool ok=true;
            for(bits x=s;x;x&=x-1)if(card(g[pos(x)]&s)<2){ok=false;break;}
            if(!ok)continue;
            // Test cuts by fixing the least set bit in the first part.
            for(bits x=s;x;x=(x-1)&s){
                if(!(x&(s&-s)))continue;
                if(e[x]+e[s^x]<2){ok=false;break;}
            }
            if(!ok)continue;
        }
        vector<int> v={n,alpha,r,2*e[s]-3*r};
        for(bits x=s;x;x&=x-1)v.push_back(u[pos(x)]);
        for(bits x=full^s;x;x&=x-1)v.push_back(u[pos(x)]);
        sort(v.begin()+4,v.begin()+4+r);
        sort(v.begin()+4+r,v.end());
        signatures.insert(v);
    }
}
#ifndef ONLY_LINK_FUNCTIONS
int main() {
    assert(__cplusplus>=201703L);
    vector<G> old(1);
    for(n=2;n<=13;++n) {
        full=bit(n)-1;
        vector<G> next;
        map<Key,vector<pair<G,Key>>> buckets;
        int explored=0;
        for(const G& g:old){
            FOR(mask,bit(n-1)) {
                if(!mask)continue;
                G f=g;
                f[n-1]=mask;
                for(bits x=mask;x;x&=x-1)f[pos(x)]=(f[pos(x)]&~mask)|bit(n-1);
                if(!valid(f))continue;
                ++explored;
                Key K=key(f),S=K;
                sort(S.begin(),S.begin()+n);
                auto& bucket=buckets[S];
                bool seen=false;
                for(const auto& w:bucket)if(same(f,w.first,K,w.second)){seen=true;break;}
                if(!seen) {
                    bucket.emplace_back(f,K);
                    next.push_back(f);
                    emit(f);
                }
            }
        }
        cerr<<n<<' '<<explored<<' '<<next.size()<<'\n';
        old.swap(next);
    }
    for(auto& row:signatures) {
        for(int i:row) cout<<i<<' ';
        cout<<'\n';
    }
}
#endif
