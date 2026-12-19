// Adapted from active_contacts/round3/RestoreSeven.cpp.
// Six independent pairs are required at order twelve by the six-label floor.
// Reuse saturation, the explicit isomorphism check and triangle routines.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main unused_caps_main
#include "../../../../pure_neighbourhoods/five/Caps.cpp"
#undef main
#pragma GCC diagnostic pop
#include <bitset>

namespace {
using Bits = bitset<256>;
struct Pair { M a, b; int cost; };
long long bases=0,pairCount=0,visits[7]{};
vector<Graph> augmented;
unordered_map<uint64_t, vector<int>> tested;

// Three extra, distinguished vertices encode the inherited bare edges.
bool fresh(Graph g, M a, M b, M c) {
    int r=12;
    for(M e:{a,b,c}) {
        g[r]=e;
        EACH(i,e) g[i]|=B(r);
        ++r;
    }
    int old=n;
    n=14;
    Labels lab{};
    auto &bucket=tested[partition(g,lab)];
    for(int id:bucket) {
        auto& h=augmented[id];
        Labels tag{};
        partition(h,tag);
        Graph choices{};
        for(int i=0;i<15;i++) for(int j=0;j<15;j++)
            if((i<12)==(j<12)&&lab[i]==tag[j])choices[i]|=B(j);
        if(iso(g,h,choices,B(15)-1)){n=old;return false;}
    }
    n=old;
    bucket.push_back(augmented.size());
    augmented.push_back(g);
    return true;
}

// Visit each feasible isomorphism class and try every one-edge deletion.
void weakenAll(Graph& g) {
    size_t old = next_gen.size();
    put(g);
    if (next_gen.size()==old) return;
    for(int u=0;u<=n;u++) EACH(v,g[u]&(B(u)-1)) {
        g[u]^=B(v); g[v]^=B(u);
        if (!tfbig(g,(B(n+1)-1)^B(u)^B(v),5,B(u)|B(v))) weakenAll(g);
        g[u]^=B(v); g[v]^=B(u);
    }
}
void restore(const Graph& g,int order,M bare,M extra,M third) {
    if (!fresh(g,bare,extra,third)) return;
    ++bases;
    int deg[16], budget=8*order+26;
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
        if ((!bare||(s&bare)!=bare)&&(s&third)!=third&&(!extra||(s&extra)!=extra)&&!tri(g,s)) {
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
    pairCount+=pairs.size();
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

    const int target=6;
    vector<int> ids;
    for (int i=0;i<int(pairs.size());++i)
        if (pairs[i].cost+(target-1)*pairs[0].cost<=budget) ids.push_back(i);
    auto search=[&](auto&& self,const vector<int>& list,int t,int left)->void {
        ++visits[t];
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

}

long long layers[14][4]{};
void append(Graph& g,int m,M old=0,M extra=0){
    ++layers[m][!!old+!!extra];
    M live=0, all=B(m)-1;
    vector<M> six;
    EACH(i,all)if(wt(g[i])<6)live|=B(i);
    auto visit=[&](auto&& self,M t,M candidates,int left)->void{
        if(!left){six.push_back(t);return;}
        while(wt(candidates)>=left){
            int i=ix(candidates);candidates^=B(i);
            M rest=candidates;
            if(old&B(i))rest&=~old;
            if(extra&B(i))rest&=~extra;
            EACH(j,t&g[i])rest&=~(g[i]&g[j]);
            self(self,t|B(i),rest,left-1);
        }
    };
    visit(visit,0,all,6);
    for(M s=live;s;s=(s-1)&live) {
        if(wt(s)>6||(old&&(s&old)==old)||(extra&&(s&extra)==extra)||tri(g,s))continue;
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
            if(!extra)append(g,m+1,B(i)|B(m),old);
            else {
                ++layers[m+1][3];
                assert(m==11);
                restore(g,m+1,B(i)|B(m),old,extra);
            }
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
    for (n=2;n<=9;++n) {
        bysize.assign(n+1,{});
        for (M s=0;s<B(n);++s) bysize[wt(s)].push_back(s);
        next_gen.clear(); buckets.clear();
        for (auto &g:curr) extend(g);
        curr.swap(next_gen);
        if (n>=8) {
            next_gen.clear(); buckets.clear();
            for (auto &g:curr) weakenAll(g);
            cout<<"order "<<n+1<<", saturated "<<curr.size()<<", all "
                <<next_gen.size()<<endl;
            for(auto& g:next_gen) append(g,n+1);
            for(int j=0;j<=3;++j)cout<<"order "<<n+1+j<<" bare "<<j
                <<" visits "<<layers[n+1+j][j]<<endl;
        }
    }
    cout<<"order 12 with three bare edges, distinct bases "<<bases
        <<", pairs "<<pairCount<<", prefixes";
    for(int t=6;t>=0;--t)cout<<" "<<visits[t];
    cout<<endl;
}
