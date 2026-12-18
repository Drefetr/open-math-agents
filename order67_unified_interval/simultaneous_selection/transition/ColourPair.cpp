// Proper-colouring pairs for simultaneous exterior insertions.
// Graph generator adapted from order67_lower33/StartSix.cpp.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <vector>
using namespace std;
using Graph = array<int,10>;
using Key = array<unsigned long long,10>;
int card(int s){return __builtin_popcount(s);}
int first(int s){return __builtin_ctz(s);}
bool independent(const Graph& g,int s){
    for(int a=s;a;a&=a-1)if(g[first(a)]&s)return false;
    return true;
}
bool no_triangle(const Graph& g,int s){
    for(int a=s;a;a&=a-1)if(!independent(g,g[first(a)]&s))return false;
    return true;
}
bool iso(const Graph& g,const Graph& f,int n){
    auto attempt=[&](auto& self,int i,int rem,array<int,10> m)->bool{
        if(i==n)return true;
        for(int q=rem;q;q&=q-1){
            int j=first(q);
            if(card(g[i])!=card(f[j]))continue;
            bool ok=true;
            for(int k=0;k<i;k++)if(((g[i]>>k)^(f[j]>>m[k]))&1)ok=false;
            if(!ok)continue;
            m[i]=j;
            if(self(self,i+1,rem^(1<<j),m))return true;
        }
        return false;
    };
    return attempt(attempt,0,(1<<n)-1,{});
}
vector<Graph> grow(const vector<Graph>& old,int n,bool links){
    map<Key,vector<Graph>> groups;
    vector<Graph> out;
    for(auto& f:old)for(int s=0;s<(1<<(n-1));s++){
        if(!(links?independent(f,s):no_triangle(f,s)))continue;
        Graph g=f;
        g[n-1]=s;
        for(int a=s;a;a&=a-1)g[first(a)]|=1<<(n-1);
        Key key{};
        for(int i=0;i<n;i++)for(int a=g[i];a;a&=a-1)
            key[i]+=1ull<<(4*card(g[first(a)]));
        sort(key.begin(),key.end());
        auto& group=groups[key];
        if(any_of(group.begin(),group.end(),[&](const Graph& p){return iso(g,p,n);}))continue;
        group.push_back(g);
        out.push_back(g);
    }
    return out;
}

#include <bitset>
using Bad = bitset<512>;

int surplus(const Graph& g, int S, const array<int,4>& sets) {
    int p = -card(S);
    for(int t=1;t<=3;t++){
        int mask=sets[0]|sets[t], best=10;
        // A chord is selected when its ends lie on the same side.
        for(int a=S;;a=(a-1)&S){
            if(card(a)<best && independent(g,a&mask) && independent(g,a&~mask)){
                int R=S^a;
                bool ok=true;
                for(int q=R&mask;q;q&=q-1){
                    if(g[first(q)]&R&~mask){ ok=false; break; }
                }
                if(ok)best=card(a);
            }
            if(!a)break;
        }
        assert(best<10);
        p+=best;
    }
    return p;
}

bool cover(const Graph &g, int n){
    vector<int> tests;
    for(int S=15;S<1<<n;S++){
        if(card(S)<4 || card(S)>7 || !no_triangle(g,S))continue;
        if(card(S)==4){
            // Only a connected four-set could need all four colours in a component.
            int u=S&-S,w=0;
            while(w!=u){w=u;for(int a=w;a;a&=a-1)u|=S&g[first(a)];}
            if(u!=S)continue;
        }
        tests.push_back(S);
    }
    vector<Bad> prev;
    auto f=[&](auto& self,int i,array<int,4> sets,int used)->bool{
        if(i==n){
            Bad b;
            for(int S:tests){
                if(!(S&sets[0]) || !(S&sets[1]) || !(S&sets[2]) || !(S&sets[3]))continue;
                if(card(S)==4){ b.set(S); continue; }
                int p=surplus(g,S,sets);
                if(card(S)==5)assert(p<=1);
                if(card(S)==6){ assert(p<=3); if(p==3)b.set(S); }
                if(card(S)==7)assert(p<=4);
            }
            if(b.none())return true;
            for(const auto &a:prev)if((a&b).none())return true;
            prev.push_back(b);
            return false;
        }
        for(int j=0;j<=used&&j<4;j++)if(!(g[i]&sets[j])){
            sets[j]|=1<<i;
            if(self(self,i+1,sets,max(used,j+1)))return true;
            sets[j]^=1<<i;
        }
        return false;
    };
    return f(f,0,{},0);
}
int main(){
    vector<Graph> gs(1);
    const int counts[]={1,1,2,4,10,29,120,685,6431,103164};
    for(int n=1;n<=9;++n){
        gs=grow(gs,n,false);
        assert(int(gs.size())==counts[n]);
        for(const auto &g:gs)assert(cover(g,n));
        printf("n=%d verified %zu\n",n,gs.size());
    }
}
