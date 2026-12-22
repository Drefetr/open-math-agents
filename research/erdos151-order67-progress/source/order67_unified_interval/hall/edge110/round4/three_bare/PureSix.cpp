// C++17. Three bare edges and a missed cap-seven region of order 15.
// Reuse the saturated generator of Caps.cpp, and extend the methods of
// active_contacts/round3/TwoBare.cpp and SixRestore.cpp.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main unused_caps_main
#include "../../../../pure_neighbourhoods/five/Caps.cpp"
#undef main
#pragma GCC diagnostic pop
// Test private pairs, allowing repeated masks, using only the inherited
// bare labels. The input h excludes bare edges, which must stay fixed.
#include <bitset>
namespace {
using Open = bitset<2048>;
struct Pair { int i,j; Open open; };
int numPairs[3], twoPairs[3], triplesAtOne[3];
void restore(const Graph &h,const Graph &b,int shape) {
    Graph g=h;
    M full=B(15)-1, high=0;
    EACH(i,full){
        assert(!(h[i]&b[i]));
        g[i]|=b[i];
        assert(wt(g[i])<=7);
        if(wt(g[i])==7) high|=B(i);
    }
    EACH(i,full) EACH(j,g[i]){
        assert(g[j]&B(i));
        assert(!has_edge(g,g[i]&g[j]));
        if(b[i]&B(j))assert(!(g[i]&g[j]));
    }
    // Along a bare edge, each remaining active contributes at most one.
    auto feasible=[&](M s,M t,int left){
        EACH(i,full) EACH(j,b[i]&(B(i)-1)){
            M e=B(i)|B(j);
            if(wt(h[i])+wt(h[j])+wt(s&e)+wt(t&e)+left<16)return false;
        }
        return true;
    };
    vector<M> masks,seven,six;
    vector<bool> independent(B(15));
    for(M s=0;s<=full;++s){
        independent[s]=!has_edge(g,s);
        if(has_edge(b,s)||tri(g,s))continue;
        assert(wt(s)<=7);
        if(feasible(s,0,9))masks.push_back(s);
        if(wt(s)==7)seven.push_back(s);
        if(wt(s)==6)six.push_back(s);
    }
    assert(seven.size()<=2048&&six.size()<=2048);
    int count=masks.size();
    vector<Open> open7(count),open6(count);
    for(int i=0;i<count;++i){
        for(size_t j=0;j<seven.size();++j)
            if(independent[masks[i]&seven[j]])open7[i].set(j);
        for(size_t j=0;j<six.size();++j)
            if(independent[masks[i]&six[j]])open6[i].set(j);
    }
    vector<Pair> pairs;
    for(int i=0;i<count;++i)for(int j=0;j<=i;++j){
        if(high&masks[i]&masks[j])continue;
        if((open7[i]&open7[j]).any())continue;
        if(feasible(masks[i],masks[j],8))pairs.push_back({i,j,open6[i]&open6[j]});
    }
    numPairs[shape]+=pairs.size();
    // Three private contacts of one label. Test each pair and the common
    // opening to a safe six. Repetition is permitted throughout.
    for(auto &p:pairs)for(auto &q:pairs)if(p.i==q.i&&p.j>=q.j)
        for(auto &r:pairs)if(r.i==p.j&&r.j==q.j)
            if((p.open&q.open).none())++triplesAtOne[shape];

    auto compatible=[&](const Pair &p,const Pair &q){
        M cover=0;
        for(int i:{p.i,p.j})for(int j:{q.i,q.j}){
            M both=masks[i]&masks[j];
            if(independent[both])cover|=both;
        }
        Open tests=p.open&q.open;
        for(size_t j=0;j<six.size();++j)
            if(tests[j]&&!(cover&six[j]))return false;
        return true;
    };
    for(auto &p:pairs)for(auto &q:pairs){
        if(!compatible(p,q))continue;
        bool ok=true;
        EACH(v,full)if(wt(g[v])+int(bool(B(v)&masks[p.i]&masks[p.j]))
                    +int(bool(B(v)&masks[q.i]&masks[q.j]))>7)ok=false;
        if(ok){
            ++twoPairs[shape];
        }
    }
}
}

namespace {
M base;
struct Row { M mates, mask; Graph upper; };
vector<Row> rows[3];
long long singles[3], sums[3];
// Remove edges from triangles in the marked neighbour mask S. The
// removed edge must occur in any newly allowed triangle-free eight.
void carveMask(Graph h,M X,M S){
    EACH(u,S) EACH(v,h[u]&S) if (h[v]&h[u]&S) {
        int a[]={(int)u,(int)v,ix(h[v]&h[u]&S),(int)u};
        for(int i=0;i<3;++i) {
            int j=a[i],l=a[i+1];
            M pair=B(j)|B(l);
            h[j]^=B(l); h[l]^=B(j);
            if (!tfbig(h,base^pair,6,pair) &&
                !tfbig(h,base^pair^X,5,pair|B(n)))
                carveMask(h,X,S);
            h[j]^=B(l); h[l]^=B(j);
        }
        return;
    }
    if(n==12&&wt(S)>wt(h[ix(X)]))return;
    rows[wt(X)].push_back({X,S,h});
}
void pre(const Graph &g){
    rows[1].clear();
    rows[2].clear();
    vector<M> seven;
    for(M s=1;s<=base;++s)
        if(wt(s)==7&&!tri(g,s))seven.push_back(s);
    // Choose X of bare mates and S of other core neighbours. For the
    // matching choose the 12-vertex projection with most induced edges.
    for(M X=1;X<=base;++X)if(wt(X)<=n-11){
        M rest=base^X;
        for(M S=rest;;S=(S-1)&rest){
            bool ok=wt(S)+wt(X)<=7 && (n>12||wt(S)<=wt(g[ix(X)]&~S));
            if(ok)for(M q:seven)if(!(X&q)&&!has_edge(g,q&S)){
                ok=false;
                break;
            }
            if(ok){
                Graph h=g;
                EACH(x,X) EACH(v,h[x]&(S|X)){
                    h[x]^=B(v);
                    h[v]^=B(x);
                }
                EACH(x,X)if(tfbig(h,base^B(x),7,B(x)))ok=false;
                if(ok){
                    ++singles[wt(X)];
                    h[n]=S;
                    EACH(v,S)h[v]|=B(n);
                    carveMask(h,X,S);
                }
            }
            if(!S)break;
        }
    }
    for(int i:{1,2})sums[i]+=rows[i].size();
}
long long match, triples, ct[3], legal[3];
M all=B(15)-1;
M bare[15],projection[8];
int shape;
struct Case {Graph g,b;};
vector<Case> cases[3];
bool same(const Case&g,const Case&h,Graph avail,M todo){
 if(!todo)return true;
 int v=ix(todo);
 EACH(i,todo) if(wt(avail[i])<wt(avail[v]))v=i;
 todo^=B(v);
 EACH(i,avail[v]){
  Graph t=avail;
  bool good=true;
  EACH(w,todo){
   if(g.g[v]&B(w)) t[w]&=h.g[i];
   else t[w]&=~(h.g[i]|B(i));
   if(g.b[v]&B(w)) t[w]&=h.b[i];
   else t[w]&=~h.b[i];
   if(!t[w]){good=false;break;}
  }
  if(good&&same(g,h,t,todo))return true;
 }
 return false;
}
// At this point the row masks need no longer be exact. Explore all
// spanning subgraphs with the same bare edges, up to labelled isomorphism.
void store(Graph h){
    EACH(i,all) EACH(j,bare[i]) if(wt(h[i])+wt(h[j])<6)return;
    Case a{h,{}};
    EACH(i,all)a.b[i]=bare[i];
    for(auto &c:cases[shape]){
        Graph avail{};
        EACH(i,all) EACH(j,all)if(wt(a.g[i])==wt(c.g[j])&&wt(a.b[i])==wt(c.b[j]))avail[i]|=B(j);
        if(same(a,c,avail,all))return;
    }
    cases[shape].push_back(a);
    restore(a.g,a.b,shape);
    EACH(a,all) EACH(b,h[a]&(B(a)-1)){
        h[a]^=B(b); h[b]^=B(a);
        M e=B(a)|B(b);
        bool good=true;
        for(M f=0;f<B(15-n);++f)
            if((projection[f]&e)==e&&tfbig(h,projection[f]^e,6,e)) {good=false;break;}
        if(good)store(h);
        h[a]^=B(b); h[b]^=B(a);
    }
}
// First remove nonprescribed edges until degree at most seven and
// K4-freeness hold. Only edges within each side can be deleted here.
void subgraph(Graph h) {
    auto remove=[&](int i,int j){
        h[i]^=B(j); h[j]^=B(i);
        M e=B(i)|B(j);
        bool good=true;
        for(M f=0;f<B(15-n);++f)
            if((projection[f]&e)==e&&tfbig(h,projection[f]^e,6,e)) {good=false;break;}
        if(good)subgraph(h);
        h[i]^=B(j); h[j]^=B(i);
    };
    EACH(a,all) {
        if(wt(h[a]|bare[a])>7) {
             EACH(b,h[a])if((a<(M)n&&b<(M)n)||(a>=(M)n&&b>=(M)n))remove(a,b);
             return;
        }
        EACH(b,bare[a])if(wt(h[a])+wt(h[b])<6)return;
    }
    EACH(a,all^base) EACH(b,h[a]&~base&(B(a)-1)){
        M common=h[a]&h[b];
        EACH(u,common)if(h[u]&common){
            int v=ix(h[u]&common);
            M quad=B(a)|B(b)|B(u)|B(v);
            EACH(x,quad) EACH(z,quad&(B(x)-1))if((x<(M)n)==(z<(M)n)) remove(x,z);
            return;
        }
    }
    ++legal[shape];
    store(h);
}
// For each subset of the omitted vertices include those vertices
// and exclude all their mates. No safe set is lost by these projections.
void assess(Graph h,M X,M Z,M W=0) {
    shape=W?0:(X&Z)?2:1;
    ++ct[shape];
    M mv[]={X,Z,W};
    fill_n(bare,15,0);
    for(int i=n;i<15;++i){bare[i]=mv[i-n]; EACH(x,bare[i])bare[x]|=B(i);}
    for(M flags=0;flags<B(15-n);++flags) {
        M rest=base;
        EACH(i,flags)rest=(rest&~mv[i])|B(i+n);
        projection[flags]=rest;
        if(W&&!tri(h,flags<<n)&&tfbig(h,rest&base,8-wt(flags),flags<<n))return;
    }
    subgraph(h);
}
void triple_test(const Row &p,const Row &q,const Row &r){
    ++triples;
    Graph h{};
    const Row* list[3]={&p,&q,&r};
    for(int i=0;i<12;++i)h[i]=p.upper[i]&q.upper[i]&r.upper[i]&base;
    for(int i=0;i<3;++i){
        auto &a=*list[i];
        if(wt(h[ix(a.mates)])<wt(a.mask))return;
        h[i+n]=a.mask;
        EACH(v,a.mask)h[v]|=B(i+n);
        for(int j=0;j<i;++j){
            auto &b=*list[j];
            if(!(a.mask&b.mates)&&!(b.mask&a.mates)){
                h[i+n]|=B(j+n); h[j+n]|=B(i+n);
            }
        }
    }
    assess(h,p.mates,q.mates,r.mates);
}
bool pair_test(const Row&p,const Row&q){
    M X=p.mates,Z=q.mates,S=p.mask,T=q.mask;
    M rest=base&~(X|Z);

    bool cross=X&T||Z&S||X&Z;
    Graph h{};
    for (int i=0;i<n;++i)h[i]=p.upper[i]&q.upper[i]&base;
    if(n==12&&(wt(S)>wt(h[ix(X)])||wt(T)>wt(h[ix(Z)])))return false;
    h[n]=S; EACH(a,S)h[a]|=B(n);
    h[n+1]=T; EACH(a,T)h[a]|=B(n+1);
    if(!cross && wt(S)+wt(X)<7 && wt(T)+wt(Z)<7){
        h[n]|=B(n+1);h[n+1]|=B(n);
    }
    if(tfbig(h,rest,6,B(n)|B(n+1)))return false;
    if(tfbig(h,base^X,7,B(n)) || tfbig(h,base^Z,7,B(n+1)))return false;
    if(tfbig(h,base,8,0))return false;
    if(n==13)assess(h,X,Z);
    return true;
}
void pairs2(const Graph&g){
    if(n==13)for(auto&p:rows[2])for(auto&q:rows[1])pair_test(p,q);
    if(n==12){
        auto &v=rows[1];
        int count=v.size();
        vector<vector<int>> friends(count);
        // Fast rejection by common openings to core six-sets. The later
        // tests still check all eight-sets for each retained pair.
        vector<M> six;
        for(M t=0;t<=base;++t)if(wt(t)==6&&!tri(g,t))six.push_back(t);
        vector<array<uint64_t,16>> sig(count);
        int length=(six.size()+63)/64;
        assert(length<=16);
        for(int i=0;i<count;++i){
            for(int j=0;j<(int)six.size();++j){
                M e=six[j];
                if(!(e&v[i].mates)&&!has_edge(v[i].upper,e&v[i].mask))
                    sig[i][j/64]|=1ull<<(j%64);
            }
        }
        auto fast=[&](int i,int j){
            M common=(v[i].mates&v[j].mask||v[j].mates&v[i].mask)?0:v[i].mask&v[j].mask;
            for(int z=0;z<length;++z){
                uint64_t overlap=sig[i][z]&sig[j][z];
                while(overlap){
                  if(!(six[64*z+__builtin_ctzll(overlap)]&common))return false;
                  overlap&=overlap-1;
                }
            }
            return true;
        };
        vector<bool> adj(count);
        for(int i=0;i<count;++i){
            fill(adj.begin(),adj.end(),false);
            for(int j=0;j<i;++j)if(v[j].mates<v[i].mates&&fast(i,j)&&pair_test(v[j],v[i])){
                ++match;
                adj[j]=true;
                friends[i].push_back(j);
                for(int t:friends[j])if(adj[t])triple_test(v[t],v[j],v[i]);
            }
        }
    }
}
}

int main() {
    k=7;
    vector<Graph> curr(1);
    curr[0][0]=B(1);
    curr[0][1]=B(0);
    for(n=2;n<=13;++n){
        bysize.assign(n+1,{});
        for(M s=0;s<B(n);++s)bysize[wt(s)].push_back(s);
        if(n>=12){
            base=B(n)-1;
            assert(curr.size()==(n==12?736:1316));
            for(auto &g:curr){pre(g);pairs2(g);}
            cout<<"core "<<n<<" parents "<<curr.size();
            for(int i=1;i<=n-11;++i){
                cout<<" singles "<<singles[i]<<" rows "<<sums[i];
                singles[i]=sums[i]=0;
            }
            if(n==12)cout<<" pairs "<<match<<" triples "<<triples;
            cout<<endl;
        }
        if(n==13)break;
        next_gen.clear();
        buckets.clear();
        for(auto &g:curr)extend(g);
        curr.swap(next_gen);
    }
    for(int j=0;j<3;++j){
        cout<<"shape "<<j<<" candidates "<<ct[j]<<" legal visits "<<legal[j]
            <<" classes "<<cases[j].size()<<" pairs "<<numPairs[j]
            <<" triples "<<triplesAtOne[j]<<" two pairs "<<twoPairs[j]
            <<endl;
        assert(!triplesAtOne[j]&&!twoPairs[j]);
        assert(numPairs[j]==(j?0:12));
        assert(cases[j].size()==(j==0?7:j==1?24:97));
    }
}
