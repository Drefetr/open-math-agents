// Seven pairs for census.cpp bases with (z,b) = (11,2). See Seven.md.
// Use the same graph mask utilities as the base enumerator.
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
struct Counts {
    long long bases=0, visits[8]{};
} counts[13][3];
void restore(const Graph& g,int order,M bare,M extra=0) {
    auto& count=counts[order][(bare!=0)+(extra!=0)];
    ++count.bases;
    int repeated[16]{}; int deg[16], budget=112;
    M end=B(order), all=end-1, full=0;
    EACH(i,all) {
        deg[i]=wt(g[i]);
        if (deg[i]==6) full|=B(i);
        budget-=deg[i];
    }

    static bool independent[2048],safe[2048];
    static Bits miss[2048];
    static bitset<512> open[2048];
    vector<M> masks[7],six,five;
    independent[0]=safe[0]=true;
    masks[0].push_back(0);
    for (M s=1;s<end;++s) {
        M q=s&(s-1),a=ix(s);
        independent[s]=independent[q]&&!(g[a]&q);
        safe[s]=safe[q]&&independent[g[a]&q]&&(s&bare)!=bare&&(s&extra)!=extra;
        if(!safe[s])continue;
        assert(wt(s)<=6);
        masks[wt(s)].push_back(s);
        if (wt(s)==6) six.push_back(s);
        if (wt(s)==5) five.push_back(s);
    }
    assert(six.size()<=256&&five.size()<=512);
    Bits cols[11]{};
    miss[0].reset();
    for(int i=0;i<(int)six.size();++i){
        miss[0].set(i);
        EACH(j,six[i])cols[j].set(i);
    }
    // Add one vertex to the mask and remove sets containing a new edge.
    for(int t=1;t<=6;++t)for(M s:masks[t]){
        M q=s&(s-1),a=ix(s);
        Bits hit;
        EACH(i,g[a]&q)hit|=cols[i];
        miss[s]=miss[q]&~(hit&cols[a]);
    }
    vector<Pair> pairs;
    // Pair costs are nondecreasing. At least six other pairs must fit.
    for(int c=0;c<=12;++c){
        if((pairs.empty()?7*c:c+6*pairs.front().cost)>budget)break;
        for(int i=max(0,c-6);i<=c/2;++i)for(M u:masks[i])for(M v:masks[c-i]){
            if(i==c-i && u<v)break;
            if ((v&u&full)||(miss[u]&miss[v]).any()) continue;
            pairs.push_back({u,v,c});
        }
    }
    if(pairs.empty())return;
    bitset<512> col[11]{};
    open[0].reset();
    for(int i=0;i<(int)five.size();++i){
        open[0].set(i);
        EACH(j,five[i])col[j].set(i);
    }
    // Add one vertex to the mask and remove sets containing a new edge.
    for(int t=1;t<=6;++t)for(M s:masks[t]){
        M q=s&(s-1),a=ix(s);
        bitset<512> hit;
        EACH(i,g[a]&q)hit|=col[i];
        open[s]=open[q]&~(hit&col[a]);
    }
    auto compatible=[&](Pair a,Pair b) {
        auto need=open[a.a]&open[a.b]&open[b.a]&open[b.b];
        if(need.none())return true;
        M cover=0;
        for (M u:{a.a,a.b}) for (M v:{b.a,b.b})
            if (independent[u&v]) cover|=u&v;
        EACH(i,cover)need&=~col[i];
        return need.none();
    };
    const int target=7;
    vector<int> ids;
    for (int i=0;i<int(pairs.size());++i)
        if (pairs[i].cost+(target-1)*pairs[0].cost<=budget) ids.push_back(i);
    vector<Pair> path;auto search=[&](auto&& self,const vector<int>& list,int t,int left)->void {
        ++count.visits[t];
        if(!t){cout<<"R "<<bare<<" "<<extra;EACH(i,all)cout<<" "<<g[i];for(auto p:path) cout<<"/"<<p.a<<" "<<p.b;cout<<endl;return;}
        for (int i:list) {
            Pair p=pairs[i];
            if (t*p.cost>left) break;
            bool ok=true;
            EACH(j,all) {
                deg[j]+=int(p.a>>j&1)+int(p.b>>j&1);
                repeated[j]+=int(p.a&p.b&B(j)?1:0); if (deg[j]>12||repeated[j]+wt(g[j])>6) ok=false;
            }
            if(ok) {
                int spend=0;int caps[5]={14,13,12,10,4};
                EACH(j,all) {
                    int budget=caps[max(0,deg[j]-8)];
                    EACH(i,g[j]) budget-=max(0,deg[i]-8);
                    if (budget<0) ok=false;
                    int lo=8+!!(bare&B(j))+!!(extra&B(j));
                    if(deg[j]+t-1+min(t-1,6-wt(g[j])-repeated[j])<lo)ok=false;
                    spend+=max(lo,deg[j])-8;
                }
                if (spend>24) ok=false;
            }
            if (ok) {
                vector<int> rest;
                if(t>1)for(auto pos=lower_bound(list.begin(),list.end(),i);pos!=list.end();++pos){
                    int j=*pos;
                    if((t-1)*p.cost+pairs[j].cost>left)break;
                    if(compatible(p,pairs[j]))rest.push_back(j);
                }
                if(t==1||!rest.empty()){path.push_back(p);self(self,rest,t-1,left-p.cost);path.pop_back();}
            }
            EACH(j,all){deg[j]-=int(p.a>>j&1)+int(p.b>>j&1); repeated[j]-=int(p.a&p.b&B(j)?1:0);}
        }
    };
    search(search,ids,target,budget);

}
}
int main(int argc,char**argv){
    string s;
    getline(cin,s);
    assert(argc==1||(argc==3&&atoi(argv[1])>=0&&atoi(argv[1])<atoi(argv[2])));
    int m;cin>>s>>m;
    assert(s=="unique"&&m==357102);
    for(int i=0;i<m;++i){
        Graph g{};
        for(int j=0;j<13;++j){cin>>g[j];assert(cin&&g[j]<2048);}
        if(argc==3 && i%atoi(argv[2])!=atoi(argv[1]))continue;
        restore(g,11,g[11],g[12]);
        if(counts[11][2].bases%5000==0)cerr<<i<<" "<<counts[11][2].visits[0]<<endl;
    }
    auto &c=counts[11][2];
    cout<<"bases "<<c.bases<<" prefixes";
    for(int i=7;i>=0;--i)cout<<" "<<c.visits[i];
    cout<<endl;
    assert(!c.visits[0]);
}
