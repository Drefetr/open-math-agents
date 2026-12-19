// g++ -O3 -std=c++17 PureResidual.cpp -o /tmp/pure-residual
// /tmp/pure-residual > /tmp/PureResidual.csv && cmp /tmp/PureResidual.csv PureResidual.csv
// Reuse the small saturated-graph enumerator. Its unused main has an implicit return.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main old_caps_main
#include "../five/Caps.cpp"
#undef main
#pragma GCC diagnostic pop

#include <map>
#include <string>
#include <tuple>

namespace residual {
using Key = tuple<int,int,string,int>;  // pure count, edges, sorted column weights, union size
struct Row {
    long long count = 0;
    string interior, contacts, adjacency;
};

struct Check {
    int size, limit;
    long long visits = 0;
    int largest = 0, independent = 0;
    map<Key,Row> rows;
    Graph contacts{}, adjacency{}, capacity{};

    string show(const Graph& a, int length) {
        string s;
        for(int i=0;i<length;i++) {
            if(i) s+=' ';
            s+=to_string(a[i]);
        }
        return s;
    }

    void record(const Graph& g, int t) {
        assert(t<=limit);
        int edges=0;
        string weights;
        M u=0;
        for(int i=0;i<t;i++) {
            edges+=wt(adjacency[i]);
            weights+=char('0'+wt(contacts[i]));
            u|=contacts[i];
        }
        sort(weights.begin(),weights.end());
        largest=max(largest,t);
        if(!edges) independent=max(independent,t);
        Row& row=rows[{t,edges/2,weights,wt(u)}];
        if(!row.count++) {
            row.interior=show(g,size);
            row.contacts=show(contacts,t);
            row.adjacency=show(adjacency,t);
        }
    }

    // A new pure vertex has contacts s on D and neighbours adj among 0,...,t-1.
    bool compatible(const Graph& g, int t, M s, M adj) {
        if(wt(s)+wt(adj)>k) return false;
        EACH(j,adj) {
            if((adjacency[j]&adj)||(contacts[j]&s)) return false;
            if(wt(contacts[j])+wt(adjacency[j])>=k) return false;
        }
        // Test all new independent subfamilies of size at least two.
        M available=(B(t)-1)^adj;
        for(M h=available;h;h=(h-1)&available) {
            M used=s;
            bool ok=true;
            EACH(j,h) {
                if(adjacency[j]&h) {ok=false;break;}
                used|=contacts[j];
            }
            if(ok && tfbig(g,(B(size)-1)&~used,k-wt(h),0)) return false;
        }
        return true;
    }

    void extend_pure(const Graph& g,const vector<M>& options,int start,int t,M full) {
        for(int i=start;i<(int)options.size();i++) {
            M s=options[i];
            if(s&full) continue;
            for(M adj=0;adj<B(t);adj++) {
                if(!compatible(g,t,s,adj)) continue;
                M packed=full;
                EACH(j,s) if(!--capacity[j]) packed|=B(j);
                contacts[t]=s;
                adjacency[t]=adj;
                EACH(j,adj) adjacency[j]|=B(t);
                record(g,t+1);
                extend_pure(g,options,i,t+1,packed);  // repetition allowed
                EACH(j,adj) adjacency[j]^=B(t);
                EACH(j,s) ++capacity[j];
            }
        }
    }

    void inspect(const Graph& g) {
        ++visits;
        M live=0;
        for(int i=0;i<size;i++) {
            assert(wt(g[i])<=k);
            capacity[i]=k-wt(g[i]);
            if(capacity[i]) live|=B(i);
        }
        vector<M> options;
        // Include the empty mask in the test. Every base size here exceeds F(k-1).
        for(M s=live;;s=(s-1)&live) {
            if(wt(s)<=k&&!has_edge(g,s)&&!tfbig(g,(B(size)-1)^s,k,0)) {
                assert(s);
                options.push_back(s);
            }
            if(!s) break;
        }
        extend_pure(g,options,0,0,0);
    }

    // Deleting an edge uv can only create new triangle-free sets containing u,v.
    void remove_edges(Graph& g,const vector<pair<int,int>>& candidates) {
        inspect(g);
        vector<pair<int,int>> live;
        for(auto [u,v]:candidates) {
            g[u]^=B(v);g[v]^=B(u);
            if(!tfbig(g,(B(size)-1)^B(u)^B(v),k-1,B(u)|B(v)))
                live.emplace_back(u,v);
            g[u]^=B(v);g[v]^=B(u);
        }
        while(!live.empty()) {
            auto [u,v]=live.back();live.pop_back();
            g[u]^=B(v);g[v]^=B(u);
            remove_edges(g,live);
            g[u]^=B(v);g[v]^=B(u);
        }
    }

    void run(int cap, int d, int bound) {
        k=cap;size=d;limit=bound;
        vector<Graph> curr(1);
        curr[0][0]=B(1);curr[0][1]=B(0);
        for(n=2;n<size;n++) {
            bysize.assign(n+1,{});
            for(M s=0;s<B(n);s++) bysize[wt(s)].push_back(s);
            next_gen.clear();buckets.clear();
            for(const auto& g:curr) extend(g);
            curr.swap(next_gen);
        }
        for(auto& g:curr) {
            vector<pair<int,int>> edges;
            for(int i=0;i<size;i++) EACH(j,g[i]&(B(i)-1)) edges.emplace_back(i,j);
            remove_edges(g,edges);
        }
        assert(!curr.empty() && largest==limit);
        cerr<<k<<' '<<size<<' '<<curr.size()<<' '<<visits<<' '<<largest<<' '
            <<independent<<' '<<rows.size()<<endl;
        for(const auto& [key,r]:rows) {
            auto [t,e,w,u]=key;
            cout<<k<<','<<size<<','<<t<<','<<e<<','<<w<<','<<u<<','<<r.count
                <<','<<r.interior<<','<<r.contacts<<','<<r.adjacency<<'\n';
        }
    }
};
}

int main() {
    cerr<<"cap d saturated visits maximum independent rows"<<endl;
    cout<<"cap,d,pure,edges,sortedWeights,union,visits,interiorMasks,contactMasks,pureMasks\n";
    residual::Check{}.run(4,6,3);
    residual::Check{}.run(4,7,0);
    residual::Check{}.run(5,8,3);
    residual::Check{}.run(5,9,1);
    residual::Check{}.run(6,10,5);
    residual::Check{}.run(6,11,1);
    residual::Check{}.run(6,12,0);
    residual::Check{}.run(7,14,1);
    residual::Check{}.run(7,13,3);
}
