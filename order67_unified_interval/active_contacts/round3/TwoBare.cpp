// C++17, compile in active_contacts/round3 with assertions enabled.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main unused_caps_main
#include "../../pure_neighbourhoods/five/Caps.cpp"
#undef main
#pragma GCC diagnostic pop

namespace {
const M base=B(13)-1;
long long singles, candidates, original, either, both;
struct Candidate { int mate; M mask; Graph upper; };
vector<Candidate> rows;

// The new vertex 13 has prescribed core mask S. The bare edge to x
// is omitted from this graph, as all cap tests use at most one of them.
void carveMask(Graph h,int x,M S) {
    EACH(u,S) EACH(v,h[u]&S) if (h[v]&h[u]&S) {
        int a[]={(int)u,(int)v,ix(h[v]&h[u]&S),(int)u};
        for(int i=0;i<3;++i) {
            int j=a[i],l=a[i+1];
            M pair=B(j)|B(l);
            h[j]^=B(l); h[l]^=B(j);
            // A newly triangle-free eight must contain both endpoints.
            // Test first without 13, then with 13 and without its mate.
            if (!tfbig(h,base^pair,6,pair) &&
                !tfbig(h,base^pair^B(x),5,pair|B(13)))
                carveMask(h,x,S);
            h[j]^=B(l); h[l]^=B(j);
        }
        return;
    }
    rows.push_back({x,S,h});
}

void examine(const Graph &g) {
    rows.clear();
    vector<M> seven;
    for(M s=1;s<=base;++s)
        if(wt(s)==7 && !tri(g,s)) seven.push_back(s);
    for(int x=0;x<13;++x) {
        for(M S=0;S<=base;++S) if(wt(S)<=6 && !(S&B(x))) {
            bool good=true;
            for(M q:seven) if(!(B(x)&q) && !has_edge(g,q&S)) {
                good=false;
                break;
            }
            if(!good) continue;
            Graph h=g;
            h[x]&=~S;
            EACH(v,g[x]&S) h[v]&=~B(x);
            if(tfbig(h,base^B(x),7,B(x))) continue;
            ++singles;
            h[13]=S;
            EACH(v,S) h[v]|=B(13);
            carveMask(h,x,S);
        }
    }
    candidates+=rows.size();

    for(const auto &p:rows) for(const auto &q:rows) if(p.mate<q.mate) {
        int x=p.mate,z=q.mate;
        M S=p.mask,T=q.mask,rest=base^B(x)^B(z);
        Graph h{};
        for(int v=0;v<13;++v) h[v]=p.upper[v]&q.upper[v]&base;
        bool cross=(S&B(z)) || (T&B(x));
        if(cross) {h[x]&=~B(z);h[z]&=~B(x);}
        if(tfbig(h,base,8,0)) continue;
        ++original;
        h[13]=S; EACH(v,S) h[v]|=B(13);
        h[14]=T; EACH(v,T) h[v]|=B(14);
        if(tfbig(h,rest|B(z),7,B(13)) || tfbig(h,rest|B(x),7,B(14))) continue;
        ++either;
        if(!cross && wt(S)<6 && wt(T)<6) {
            h[13]|=B(14);
            h[14]|=B(13);
        }
        if(tfbig(h,rest,6,B(13)|B(14))) continue;
        ++both;

        int forced[15]{};
        for(int a=0;a<15;++a) EACH(b,h[a]&(B(a)-1)) {
            h[a]^=B(b); h[b]^=B(a);
            bool essential=false;
            for(int i:{x,13}) for(int j:{z,14})
                if(tfbig(h,rest|B(i)|B(j),8,0)) essential=true;
            if(essential) {++forced[a];++forced[b];}
            h[a]^=B(b); h[b]^=B(a);
        }
        for(int a:{x,z,13,14}) ++forced[a];
        assert(*max_element(forced,forced+15)>=8);
    }
}
}

int main() {
    k=7;
    vector<Graph> curr(1);
    curr[0][0]=B(1);
    curr[0][1]=B(0);
    for(n=2;n<13;++n) {
        bysize.assign(n+1,{});
        for(M s=0;s<B(n);++s) bysize[wt(s)].push_back(s);
        next_gen.clear();
        buckets.clear();
        for(auto &g:curr) extend(g);
        curr.swap(next_gen);
    }
    for(auto &g:curr) examine(g);
    cout<<"parents "<<curr.size()<<" singles "<<singles<<" candidates "<<candidates
        <<" original "<<original<<" either "<<either<<" both "<<both<<endl;
    assert(curr.size()==1316 && singles==317484 && candidates==16304);
    assert(original==251981 && either==8221 && both==11);
}
