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
vector<Graph> grow(const vector<Graph>& old,int n){
    map<Key,vector<Graph>> groups;
    vector<Graph> out;
    for(auto& f:old)for(int s=0;s<(1<<(n-1));s++){
        if(!independent(f,s))continue;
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
bool shape(int m,const vector<pair<int,int>>& ed,int D){
  int part[2][8];
  for(int t=0;t<2;t++)for(int i=0;i<m;i++)part[t][i]=i;
  for(int e=0;e<(int)ed.size();e++){
   auto [i,j]=ed[e];int t=(D>>e)&1;int *p=part[t];
   int a=p[i],b=p[j]; for(int k=0;k<m;k++)if(p[k]==b)p[k]=a;
  }
  // Type 0 corresponds to a shared active endpoint, hence at most five spokes.
  for(int i=0;i<m;i++)if(count(part[0],part[0]+m,i)>5)return false;
  int arc[2][8]={},rel[8]={};
  for(int i=0;i<m;i++)for(int j=0;j<i;j++)
   if(part[0][i]==part[0][j]&&part[1][i]==part[1][j])return false;
  for(int e=0;e<(int)ed.size();e++){
   auto [i,j]=ed[e];int t=1-((D>>e)&1);
   int a=part[t][i],b=part[t][j];arc[t][a]|=1<<b;arc[t][b]|=1<<a;
   rel[i]|=1<<j;rel[j]|=1<<i;
  }
  for(int i=0;i<m;i++)for(int j=0;j<i;j++)
   for(int t=0;t<2;t++)if(part[t][i]==part[t][j]&&((arc[t^1][part[t^1][i]]>>part[t^1][j])&1)!=((rel[i]>>j)&1))return false;
  return true;
}
int main(){
    vector<Graph> gs(1);
    for(int m=1;m<=8;m++){
        gs=grow(gs,m);
        if(m<2)continue;
        int limit=1<<m,ng=0,types=0,cases=0;
        for(auto g:gs){
            // Isolates can be assigned arbitrarily and then complemented.
            if(count(g.begin(),g.begin()+m,0))continue;
            ng++;
            vector<pair<int,int>> edges;
            for(int i=0;i<m;i++)for(int j=0;j<i;j++)if(g[i]>>j&1)edges.emplace_back(i,j);
            int E=(1<<edges.size())-1;
            for(int A=0;A<=E;A++){
                // With no exterior chord, use the actual good colouring.
                if(A==E||!shape(m,edges,A))continue;
                vector<int> proper;
                for(int p=0;p<limit;p++){
                    bool ok=true;
                    for(int e=0;e<(int)edges.size();e++)if(!(A>>e&1)){
                        auto [i,j]=edges[e];
                        if(!(((p>>i)^(p>>j))&1)){ok=false;break;}
                    }
                    if(ok)proper.push_back(p);
                }
                if(proper.empty()){
                    types++;
                    vector<int> costs(E+1,20);
                    for(int c=0;c<=E;c++){
                        for(int p=0;p<limit;p++){
                            if(card(p)>=costs[c])continue;
                            bool ok=true;
                            for(int e=0;e<(int)edges.size();e++){
                                auto [i,j]=edges[e];
                                int d=((p>>i)&1)+((p>>j)&1)+((c>>e)&1);
                                if(d==0||d==3){ok=false;break;}
                            }
                            if(ok)costs[c]=card(p);
                        }
                    }
                    int bad=0;
                    for(int c=0;c<=E;c++){
                        cases++;
                        bad=max(bad,costs[c]+costs[c^A]-m);
                    }
                    assert(bad<=1);
                    continue;
                }
                types++;
                for(int c=A;c>=0;c=c?(c-1)&A:-1){
                    if(c<(A^c))continue; // Exchange the two comparisons.
                    cases++;
                    auto good=[&](int p){
                        for(int e=0;e<(int)edges.size();e++)if(A>>e&1){
                            auto [i,j]=edges[e];
                            int d=((p>>i)&1)+((p>>j)&1)+((c>>e)&1);
                            if(d==0||d==3)return false;
                        }
                        return true;
                    };
                    assert(any_of(proper.begin(),proper.end(),good));
                }
            }
        }
        printf("m=%d graphs=%d types=%d colourings=%d\n",m,ng,types,cases);
    }
}
