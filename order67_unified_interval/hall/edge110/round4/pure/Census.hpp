// Based on active_contacts/round3/RestoreSeven.cpp. Compile as C++17.
#pragma once
// Reuse saturation, the explicit isomorphism check and triangle routines.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main unused_caps_main
#include "../../../../pure_neighbourhoods/five/Caps.cpp"
#undef main
#pragma GCC diagnostic pop

namespace {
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

// Add a vertex with one new bare edge, preserving the earlier one if present.
template<typename Check>
void append(Check& check, Graph& g,int m,M old=0){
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
            if(m>=10)check(g,m+1,B(i)|B(m),old);
            if(!old)append(check,g,m+1,B(i)|B(m));
        }
        EACH(i,s)g[i]^=B(m);
        g[m]=0;
    }
}
// Visit bare-free bases from first through last, then attach bare endpoints.
template<typename Check>
void generate(int first, int last, Check check) {
    k=6;
    vector<Graph> curr(1);
    curr[0][0]=B(1); curr[0][1]=B(0);
    for (n=2;n<last;++n) {
        bysize.assign(n+1,{});
        for (M s=0;s<B(n);++s) bysize[wt(s)].push_back(s);
        next_gen.clear(); buckets.clear();
        for (auto &g:curr) extend(g);
        curr.swap(next_gen);
        if (n+1>=first) {
            next_gen.clear(); buckets.clear();
            for (auto &g:curr) {
                vector<pair<int,int>> edges;
                for (int i=0;i<=n;i++) EACH(j,g[i]&(B(i)-1)) edges.emplace_back(i,j);
                subgraphs(g,edges);
            }

            cout<<"order "<<n+1<<", saturated "<<curr.size()<<", all "
                <<next_gen.size()<<endl;
            const int sizes[]={11005,9133,403,8};
            assert(next_gen.size()==sizes[n-8]);
            for (auto& g:next_gen) {
                if(n>=10) check(g,n+1,0,0);
                if(n<=10) append(check,g,n+1);
            }
        }
    }
}
} // namespace
