// Verify proper four-colourability through order ten and arbitrary chord
// extension on triangle-free links through order seven.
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
void check_small(){
    vector<Graph> graphs(1);
    for(int n=1;n<=8;n++){
        graphs=grow(graphs,n,false);
        long long checked=0;
        // In a smallest exception of minimum degree four delete adjacent x,y.
        for(auto& g:graphs){
            bool eligible=true;
            for(int i=0;i<n;i++)if(card(g[i])<2)eligible=false;
            if(!eligible)continue;
            vector<int> sets;
            for(int s=0;s<(1<<n);s++)if(card(s)>=3&&no_triangle(g,s))sets.push_back(s);
            vector<array<int,4>> colours;
            auto fill=[&](auto& self,int i,array<int,4> parts,int used)->void{
                if(i==n){colours.push_back(parts);return;}
                for(int j=0;j<4&&j<=used;j++)if(!(parts[j]&g[i])){
                    auto p=parts;p[j]|=1<<i;
                    self(self,i+1,p,max(j+1,used));
                }
            };
            fill(fill,0,{},0);
            for(int a:sets)for(int b:sets)if(b<=a&&independent(g,a&b)){
                bool ok=true;
                for(int i=0;i<n;i++)if(card(g[i])+((a>>i)&1)+((b>>i)&1)<4)ok=false;
                if(!ok)continue;
                checked++;
                bool extend=false;
                for(auto& p:colours){
                    for(int j=0;j<4;j++)if(!(a&p[j]))
                        for(int k=0;k<4;k++)if(j!=k&&!(b&p[k]))extend=true;
                    if(extend)break;
                }
                assert(extend);
            }
        }
        printf("K4-free base order %d representatives %zu adjacent extensions %lld\n",n,graphs.size(),checked);
    }
}
void check_links(){
    vector<Graph> graphs(1);
    for(int n=1;n<=7;n++){
        graphs=grow(graphs,n,true);
        int worst=0, patterns=0;
        for(auto& g:graphs){
            vector<int> pairs;
            for(int i=0;i<n;i++)for(int j=0;j<i;j++)if((g[i]>>j)&1)pairs.push_back((1<<i)|(1<<j));
            for(int m=0;m<(1<<(int)pairs.size());m++){
                int best=n+1;
                patterns++;
                for(int s=0;s<(1<<n);s++)if(card(s)<best){
                    bool ok=true;
                    for(int j=0;j<(int)pairs.size();j++){
                        int c=card(s & pairs[j])+((m>>j)&1);
                        if(!c||c==3){ok=false;break;}
                    }
                    if(ok)best=card(s);
                }
                worst=max(worst,best);
                assert(best<=(n+1)/2);
            }
        }
        printf("Triangle-free order %d representatives %zu chord patterns %d maximum %d\n",n,graphs.size(),patterns,worst);
    }
}
int main(){check_links();check_small();}
