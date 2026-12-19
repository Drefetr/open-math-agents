// Compile from active_contacts/round3 with C++17, assertions enabled.
// Reuse saturation, the explicit isomorphism check and triangle routines.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main unused_caps_main
#include "../../pure_neighbourhoods/five/Caps.cpp"
#undef main
#pragma GCC diagnostic pop
#include <bitset>

namespace {
using Bits = bitset<256>;
struct Pair { M a, b; int cost; };
struct Counts {
    long long bases=0, pairs=0, triples=0, visits[8]{}, withTriple[8]{};
} counts[13][3];

// After each edge deletion, only sets using both ends can have become
// triangle-free. Search in reverse list order, keeping every feasible graph.
void subgraphs(Graph& g, const vector<pair<int,int>>& live) {
    put(g);
    vector<pair<int,int>> options;
    for (auto [u,v] : live) {
        g[u]^=B(v); g[v]^=B(u);
        if (!tfbig(g,(B(n+1)-1)^B(u)^B(v),5,B(u)|B(v)))
            options.emplace_back(u,v);
        g[u]^=B(v); g[v]^=B(u);
    }
    while (!options.empty()) {
        auto [u,v]=options.back();
        options.pop_back();
        g[u]^=B(v); g[v]^=B(u);
        subgraphs(g,options);
        g[u]^=B(v); g[v]^=B(u);
    }
}

void restore(const Graph& g,int order,M bare,M extra=0) {
    auto& count=counts[order][(bare!=0)+(extra!=0)];
    ++count.bases;
    int deg[16], budget=8*order+30;
    M end=B(order), all=end-1, full=0;
    EACH(i,all) {
        deg[i]=wt(g[i]);
        if (deg[i]==6) full|=B(i);
        budget-=deg[i];
    }
    vector<char> independent(end);
    vector<M> masks,six,five;
    for (M s=0;s<end;++s) {
        independent[s]=!has_edge(g,s);
        if ((!bare||(s&bare)!=bare)&&(!extra||(s&extra)!=extra)&&!tri(g,s)) {
            masks.push_back(s);
            if (wt(s)==6) six.push_back(s);
            if (wt(s)==5) five.push_back(s);
        }
    }
    assert(six.size()<=256);
    vector<Bits> miss(end);
    vector<Pair> pairs;
    for (M u:masks) {
        for (unsigned j=0;j<six.size();++j)
            if (independent[u&six[j]]) miss[u].set(j);
        for (M v:masks) {
            if (v>u) break;
            if ((v&u&full)||(miss[u]&miss[v]).any()) continue;
            pairs.push_back({u,v,wt(u)+wt(v)});
        }
    }
    count.pairs+=pairs.size();
    if (order==12&&!bare) { assert(pairs.empty()); return; }

    vector<vector<M>> peers(end);
    vector<vector<M>> triples;
    // The masks in a triple are in nonincreasing order. The outer
    // pair list uses ascending first mask, then ascending second.

    for(const auto& p:pairs){
        peers[p.a].push_back(p.b);
        for(M w:peers[p.b]){
            if ((w&(p.a|p.b)&full)||(miss[p.a]&miss[w]).any())continue;
            bool ok=true;
            for(M x:five)if(independent[x&p.a]&&independent[x&p.b]&&independent[x&w]){ok=false;break;}
            if(ok) { ++count.triples; triples.push_back({p.a,p.b,w}); }
        }
    }

    if(!bare||order==12) assert(triples.empty());
    // A quadruple would have two overlapping consecutive triples
    // and would hit every safe four.

    for(const auto& a:triples)for(const auto& b:triples){
        if(a[0]==b[1]&&a[1]==b[2]){
            bool ok=false;
            for(M x:masks)if(wt(x)==4&&independent[x&a[0]]&&independent[x&a[1]]&&independent[x&a[2]]&&independent[x&b[0]]){ok=true;break;}
            assert(ok);
        }
    }
    if (pairs.empty()) return;
    sort(pairs.begin(),pairs.end(),[](Pair a,Pair b){ return a.cost<b.cost; });
    auto compatible=[&](Pair a,Pair b) {
        M cover=0;
        for (M u:{a.a,a.b}) for (M v:{b.a,b.b})
            if (independent[u&v]) cover|=u&v;
        for (M x:five)
            if (!(x&cover)&&independent[x&a.a]&&independent[x&a.b]&&
                independent[x&b.a]&&independent[x&b.b]) return false;
        return true;
    };

    const int target=extra?6:order==12?5:bare?7:6;
    vector<int> ids;
    for (int i=0;i<int(pairs.size());++i)
        if (pairs[i].cost+(target-1)*pairs[0].cost<=budget) ids.push_back(i);
    auto search=[&](auto&& self,const vector<int>& list,int t,int left)->void {
        ++count.visits[t];
        assert(t>0);
        for (int i:list) {
            Pair p=pairs[i];
            if (t*p.cost>left) break;
            bool ok=true;
            EACH(j,all) {
                deg[j]+=int(p.a>>j&1)+int(p.b>>j&1);
                if (deg[j]>12) ok=false;
            }
            if (ok) {
                vector<int> rest;
                for (int j:list)
                    if (j>=i&&compatible(p,pairs[j])) rest.push_back(j);
                self(self,rest,t-1,left-p.cost);
            }
            EACH(j,all) deg[j]-=int(p.a>>j&1)+int(p.b>>j&1);
        }
    };
    search(search,ids,target,budget);

    if(triples.empty())return;
    // For the mixed case sort triples before pairs. If at least one
    // triple is used, the first chosen group must be a triple.
    vector<vector<M>> gs=triples;
    for(auto p:pairs)gs.push_back({p.a,p.b});
    auto canJoin=[&](const vector<M>& a,const vector<M>& b){
        for(M u=1;u<B(a.size());u++)if(wt(u)>=2)
        for(M v=1;v<B(b.size());v++)if(wt(v)>=2){
            int t=9-wt(u)-wt(v);
            M cover=0;
            EACH(i,u)EACH(j,v)if(independent[a[i]&b[j]])cover|=a[i]&b[j];
            for(M x:masks)if(wt(x)==t&&!(x&cover)){
               bool missed=true;
               EACH(i,u)if(!independent[x&a[i]])missed=false;
               EACH(j,v)if(!independent[x&b[j]])missed=false;
               if(missed)return false;
            }
        }
        return true;
    };
    ids.clear();
    for(int i=0;i<int(gs.size());++i)ids.push_back(i);
    auto grow=[&](auto&& self,const vector<int>& list,int t,int left)->void {
        ++count.withTriple[t];assert(t>0);
        for(int i:list){
            if((t==target&&gs[i].size()==2)||(t==1&&gs[i].size()==3))continue;
            int cost=0;
            bool ok=true;
            for(M u:gs[i])EACH(j,u){if(++deg[j]>12)ok=false;cost++;}
            if(ok&&cost<=left){
                vector<int> rest;
                for(int j:list)if(j>=i&&canJoin(gs[i],gs[j]))rest.push_back(j);
                self(self,rest,t-int(gs[i].size())+1,left-cost);
            }
            for(M u:gs[i])EACH(j,u)--deg[j];
        }
    };
    grow(grow,ids,target,budget);
}

// Add a vertex with one new bare edge, preserving the earlier one if present.
void append(Graph& g,int m,M old=0){
    M live=0, all=B(m)-1;
    vector<M> six;
    EACH(i,all)if(wt(g[i])<6)live|=B(i);
    for(M q=1;q<=all;q++)if(wt(q)==6&&(!old||(q&old)!=old)&&!tri(g,q))six.push_back(q);
    for(M s=live;s;s=(s-1)&live) {
        if(wt(s)>6||(old&&(s&old)==old)||tri(g,s))continue;
        M choices=s;
        EACH(i,s)if(g[i]&s)choices^=B(i);
        if(!choices)continue;
        for(M q:six)if(!has_edge(g,s&q)){
            choices&=q;
            if(!choices)break;
        }
        if(!choices)continue;
        g[m]=s;
        EACH(i,s)g[i]|=B(m);
        EACH(i,choices) {
            assert(m<12);  // No two-bare extension to order thirteen.
            restore(g,m+1,B(i)|B(m),old);
            if(!old)append(g,m+1,B(i)|B(m));
        }
        EACH(i,s)g[i]^=B(m);
        g[m]=0;
    }
}
} // namespace
int main() {
    k=6;
    vector<Graph> curr(1);
    curr[0][0]=B(1); curr[0][1]=B(0);
    for (n=2;n<=12;++n) {
        bysize.assign(n+1,{});
        for (M s=0;s<B(n);++s) bysize[wt(s)].push_back(s);
        next_gen.clear(); buckets.clear();
        for (auto &g:curr) extend(g);
        curr.swap(next_gen);
        if (n>=9&&n<=11) {
            next_gen.clear(); buckets.clear();
            for (auto &g:curr) {
                vector<pair<int,int>> edges;
                for (int i=0;i<=n;i++) EACH(j,g[i]&(B(i)-1)) edges.emplace_back(i,j);
                subgraphs(g,edges);
            }

            cout<<"order "<<n+1<<", saturated "<<curr.size()<<", all "
                <<next_gen.size()<<endl;
            assert(next_gen.size()==(n==9?9133:n==10?403:8));
            for (auto& g:next_gen) {
                if(n>=10) restore(g,n+1,0);
                if(n<=10) append(g,n+1);
            }
        }
    }
    assert(curr.empty());
    for(int z:{11,12}) for(int b=0;b<=z-10;++b) {
        auto& c=counts[z][b];
        cout<<"order "<<z<<" bare "<<b<<" visits "<<c.bases
            <<" pairs "<<c.pairs<<" triples "<<c.triples<<" prefixes";
        for(int t=7;t>=0;--t) cout<<' '<<c.visits[t];
        if(c.triples) {
            cout<<" with triple";
            for(int t=7;t>=0;--t) cout<<' '<<c.withTriple[t];
        }
        cout<<endl;
    }
}
