// C++17, assertions enabled. Adapted from active_contacts/round3/TwoBare.cpp.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main unused_caps_main
#include "../../../../pure_neighbourhoods/five/Caps.cpp"
#undef main
#pragma GCC diagnostic pop

namespace {
constexpr int ORDER=12;
const M base=B(ORDER)-1;
long long singles, candidates;
struct Candidate { int mate; M mask; Graph upper; };
vector<Candidate> rows;

// The new vertex ORDER has prescribed core mask S. The bare edge to x
// is omitted from this graph, as all cap tests use at most one of them.
void carveMask(Graph h,int x,M S) {
    EACH(u,S) EACH(v,h[u]&S) if (h[v]&h[u]&S) {
        int a[]={(int)u,(int)v,ix(h[v]&h[u]&S),(int)u};
        for(int i=0;i<3;++i) {
            int j=a[i],l=a[i+1];
            M pair=B(j)|B(l);
            h[j]^=B(l); h[l]^=B(j);
            // A newly triangle-free eight must contain both endpoints.
            // Test first without ORDER, then with ORDER and without its mate.
            if (!tfbig(h,base^pair,(k-1),pair) &&
                !tfbig(h,base^pair^B(x),(k-2),pair|B(ORDER)))
                carveMask(h,x,S);
            h[j]^=B(l); h[l]^=B(j);
        }
        return;
    }
    rows.push_back({x,S,h});
}

vector<int> indices;
long long visits[4], passed[4];
// Rows in increasing mate order. The core is a projection chosen
// to maximise the number of edges before completion.
void choose(Graph h,int count,int first) {
    assert(count<4);
    for(int p=first;p<(int)rows.size();++p) {
        auto &r=rows[p];
        int x=r.mate, y=ORDER+count;
        if(count && x<=rows[indices.back()].mate) continue;
        if(ORDER-x<4-count) break;
        ++visits[count];
        Graph u=h;
        for(int a=0;a<ORDER;++a) u[a]&=(r.upper[a]|~base);
        u[y]=r.mask; EACH(j,r.mask) u[j]|=B(y);
        for(int j=0;j<count;++j) {
            int z=rows[indices[j]].mate,t=ORDER+j;
            if((r.mask&B(z))||(rows[indices[j]].mask&B(x))) {
                u[z]&=~B(x);u[x]&=~B(z);
            } else if(wt(r.mask)<k-1 && wt(rows[indices[j]].mask)<k-1) {
                u[t]|=B(y);u[y]|=B(t);
            }
        }
        // Flipping only one bare pair cannot increase the core edge count.
        if(wt(u[x]&base)<wt(r.mask)) continue;
        bool bad=false;
        for(int j=0;j<count;++j) {
            auto &q=rows[indices[j]];
            if(wt(u[q.mate]&base)<wt(q.mask)) bad=true;
        }
        if(bad) continue;
        indices.push_back(p);
        // Does any projection contain a triangle-free eight?
        // After a trial edge deletion require both endpoints.
        auto cap=[&](int a,int b) {
            M pair=0;
            if(a>=0) pair=B(a)|B(b);
            for(int s=(1<<(count+1))-1;s>=0;--s) {
                M use=base;
                for(int j=0;j<=count;++j) if(s&B(j)) use^=B(rows[indices[j]].mate)|B(ORDER+j);
                if((pair&use)!=pair) continue;
                if(tfbig(u,use^pair,k+1-wt(pair),pair))return true;
            }
            return false;
        };
        if(!count || !cap(-1,-1)) {
            ++passed[count];
            // Forced edges include bare edges, specified masks and
            // every other edge whose deletion would break a cap.
            int inc[16]{};
            for(int j=0;j<=count;++j) {
                auto &q=rows[indices[j]];
                ++inc[q.mate]; inc[ORDER+j]=1+wt(q.mask); EACH(a,q.mask) ++inc[a];
            }
            for(int a=0;!bad&&a<=y;++a) EACH(b,u[a]&(B(a)-1)) {
                if(a>=ORDER&&b<ORDER)continue;
                u[a]^=B(b);u[b]^=B(a);
                if(cap(a,b) && (++inc[a]>k||++inc[b]>k)) bad=true;
                u[a]^=B(b);u[b]^=B(a);
                if(bad)break;
            }
            if(!bad)choose(u,count+1,p+1);
        }
        indices.pop_back();
    }
}

void examine(const Graph &g) {
    rows.clear();
    vector<M> seven;
    for(M s=1;s<=base;++s)
        if(wt(s)==k && !tri(g,s)) seven.push_back(s);
    for(int x=0;x<ORDER;++x) {
        for(M S=0;S<=base;++S) if(wt(S)<=(k-1) && !(S&B(x)) && wt(S)<=wt(g[x]&~S)) {
            bool good=true;
            for(M q:seven) if(!(B(x)&q) && !has_edge(g,q&S)) {
                good=false;
                break;
            }
            if(!good) continue;
            Graph h=g;
            h[x]&=~S;
            EACH(v,g[x]&S) h[v]&=~B(x);
            if(tfbig(h,base^B(x),k,B(x))) continue;
            ++singles;
            h[ORDER]=S;
            EACH(v,S) h[v]|=B(ORDER);
            carveMask(h,x,S);
        }
    }
    candidates+=rows.size();
    choose(g,0,0);

}
}

int main() {
    k=7;
    vector<Graph> curr(1);
    curr[0][0]=B(1);
    curr[0][1]=B(0);
    for(n=2;n<ORDER;++n) {
        bysize.assign(n+1,{});
        for(M s=0;s<B(n);++s) bysize[wt(s)].push_back(s);
        next_gen.clear();
        buckets.clear();
        for(auto &g:curr) extend(g);
        curr.swap(next_gen);
    }
    for(auto &g:curr) examine(g);
    cout<<"parents "<<curr.size()<<" singles "<<singles<<" candidates "<<candidates<<endl;
    assert(curr.size()==736 && singles==783118 && candidates==719723);
    const long long trials[]={471017,211414466,232894870,2463165};
    const long long good[]={471017,759871,23276,16};
    for(int j=0;j<4;++j) {
        cout<<"rows "<<j+1<<" tried "<<visits[j]<<" passed "<<passed[j]<<endl;
        assert(visits[j]==trials[j] && passed[j]==good[j]);
    }
    cout<<"No four-row selection passes the forced degree test."<<endl;
}
