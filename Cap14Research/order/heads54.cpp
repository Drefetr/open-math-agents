// Budget-49 head audit, independent of the archived eleven-position census.
// With assertions enabled, compile for example as follows
//   g++ -std=c++17 -O2 heads54.cpp -o heads54
#include <algorithm>
#include <iostream>
#include <vector>
#include <map>
#include <array>
#include <cassert>
#include <cstdint>
#ifdef NDEBUG
#error "The head audit requires assertions."
#endif
using namespace std;
constexpr int D=9;
int n;
using Graph=array<int,D>;
using Signature=array<uint64_t,D>;
using Box=map<Signature,vector<Graph>>;
int pc(unsigned a) {
    int count = 0;
    for (; a; a &= a - 1) ++count;
    return count;
}
int fst(unsigned a) {
    assert(a);
    int index = 0;
    while ((a & 1u) == 0) { a >>= 1; ++index; }
    return index;
}
int bit(int a){return 1<<a;}
int all(){return bit(n)-1;}
bool edge(const Graph&g,int i,int j){return (g[i]>>j)&1;}
bool triangle_free(const Graph&g,int mask){
    for(int s=mask;s;s&=s-1){
        int row=g[fst(s)]&mask;
        for(int r=row;r;r&=r-1)if(g[fst(r)]&row)return false;
    }
    return true;
}
Signature sig(const Graph&g){
    Signature s{};
    for(int i=0;i<n;i++)for(int a=g[i];a;a&=a-1)
        s[i]+=uint64_t(1)<<(4*pc(g[fst(a)]));
    return s;
}
bool iso(const Graph&g,const Graph&r){
    Signature u=sig(g),v=sig(r);
    Graph domains{};
    for(int i=0;i<n;i++) for(int j=0;j<n;j++)if(u[i]==v[j])domains[i]|=bit(j);
    int match[D]={};
    auto visit=[&](auto&&self,Graph dp,int z)->bool{
        if(!z){
            for(int i=0;i<n;i++)for(int j=0;j<n;j++){
                assert(i==j||match[i]!=match[j]);
                assert(edge(g,i,j)==edge(r,match[i],match[j]));
            }
            return true;
        }
        int a=fst(z);
        for(int s=z;s;s&=s-1)if(pc(dp[fst(s)])<pc(dp[a]))a=fst(s);
        z^=bit(a);
        for(int cand=dp[a];cand;cand&=cand-1){
            int b=match[a]=fst(cand);
            Graph e=dp;
            bool possible=true;
            for(int s=z;s;s&=s-1){
                int j=fst(s);
                e[j]&=edge(g,j,a)?r[b]:all()^r[b]^bit(b);
                if(!e[j]){possible=false;break;}
            }
            if(possible&&self(self,e,z))return true;
        }
        return false;
    };
    return visit(visit,domains,all());
}
bool fresh(const Graph&g,Box&box){
    auto s=sig(g);
    sort(s.begin(),s.end());
    for(const Graph&h:box[s])if(iso(g,h))return false;
    box[s].push_back(g);
    return true;
}
bool valid(const Graph&g,const Graph&p){
    for(int i=0;i<n;i++){
        int x=p[i];
        if(!(0<=x&&x<n&&(x==i||edge(g,i,x))))return false;
    }
    auto red=[&](int i,int j){return p[i]==j||p[j]==i;};
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(edge(g,i,j)){
        int a=p[i],b=p[j];
        if(!red(i,j)&&a!=i&&b!=j&&!edge(g,i,b)&&!edge(g,j,a))return false;
        for(int e=g[i]&g[j];e;e&=e-1){
            int k=fst(e);
            if(red(i,j)==red(j,k)&&red(i,j)==red(k,i))return false;
        }
    }
    return true;
}
using Triangle=array<int,3>;
bool heads(const Graph&g){
    Graph p{},r{};
    vector<Triangle> triples;
    for(int i=0;i<n;i++){
        p[i]=i;
        for(int j=0;j<i;j++)if(edge(g,i,j))
            for(int e=g[i]&g[j]&(bit(j)-1);e;e&=e-1)
                triples.push_back({i,j,fst(e)});
    }
    auto dfs=[&](auto&&self,int t)->bool{
        while(t<int(triples.size())){
            auto [a,b,c]=triples[t];
            if(!(edge(r,a,b)||edge(r,a,c)||edge(r,b,c)))break;
            t++;
        }
        if(t==int(triples.size()))return true;
        for(int x:triples[t])if(p[x]==x)for(int y:triples[t])if(x!=y&&!(r[x]&r[y])){
            bool possible=true;
            for(int q=g[x];q;q&=q-1){
                int j=fst(q);
                if(j!=y&&p[j]!=j&&p[j]!=x&&!edge(g,x,p[j])&&!edge(g,y,j)){possible=false;break;}
            }
            if(!possible)continue;
            p[x]=y;r[x]|=bit(y);r[y]|=bit(x);
            if(self(self,t+1))return true;
            p[x]=x;r[x]^=bit(y);r[y]^=bit(x);
        }
        return false;
    };
    if(!dfs(dfs,0))return false;
    assert(valid(g,p));
    return true;
}
bool triple(const Graph&g){
    if(n!=9)return false;
    for(int a=1;a<=all();a++)if(pc(a)==3)
    for(int b=1;b<=all();b++)if(pc(b)==3&&!(a&b)){
        int c=all()^a^b;
        bool good=true;
        for(int k:{a,b,c})for(int q=k;q;q&=q-1)
            if((all()^k)&~g[fst(q)])good=false;
        if(good)return true;
    }
    return false;
}
int ecount(const Graph&g){
    int e=0;
    for(int i=0;i<n;i++)e+=pc(g[i]);
    return e/2;
}
int main(){
    vector<Graph> prev(1);
    for(n=1;n<=D;n++){
        Box box;
        vector<Graph> next;
        int raw=0,accepted=0,exceptions=0;
        map<int,int> total,eligible,unique;
        for(const Graph&h:prev)for(int a=0;a<bit(n-1);a++){
            int d=pc(a);
            bool low=true;
            for(int i=0;i<n-1;i++)
                if(pc(h[i])+((a>>i)&1)<d){low=false;break;}
            if(!low||!triangle_free(h,a))continue;
            Graph g=h;
            g[n-1]=a;
            for(int e=a;e;e&=e-1)g[fst(e)]|=bit(n-1);
            raw++;
            int m=ecount(g);
            int bill=m;
            for(int i=0;i<n;i++)bill+=max(2,8-pc(g[i]));
            if(n>=8&&bill>49)continue;
            eligible[m]++;
            if(!fresh(g,box))continue;
            unique[m]++;
            if(n>=7){
                if(heads(g))accepted++;
                else{
                    exceptions++;
                    assert(triple(g));
                    cout<<"order "<<n<<" triple";
                    for(int x:g)cout<<" "<<x;
                    cout<<endl;
                }
            }
            if(n<9)next.push_back(g);
        }
        if (n == 7) assert(accepted == 685 && exceptions == 0);
        if (n == 8) assert(accepted == 1155 && exceptions == 0);
        if (n == 9) assert(accepted == 136 && exceptions == 1);
        int t=0;
        for(auto [e,count]:eligible)t+=count;
        cout<<n<<" raw "<<raw<<" eligible "<<t<<" accepted "<<accepted<<" no head "<<exceptions<<" next "<<next.size()<<endl;
        if(n>=7){
            for(auto [e,count]:unique)cout<<e<<":"<<count<<" ";
            cout<<endl;
        }
        prev.swap(next);
    }
}
