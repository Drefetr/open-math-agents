// Private pairs with at most one bare edge on eleven missed positions,
// and with at most two on twelve. See Seven.md for the target and budget.
#include "Census.hpp"
#include <bitset>

namespace {
using Bits = bitset<256>;
struct Pair { M a, b; int cost; };
struct Counts { long long bases=0, pairs=0, visits[8]{}; } counts[13][3];
void restore(const Graph& g,int order,M bare,M extra=0) {
    auto& count=counts[order][(bare!=0)+(extra!=0)];
    ++count.bases;
    int repeated[16]{}; int deg[16], budget=8*order+20+2*((bare!=0)+(extra!=0));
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

    const int target=(order==12?3:5)+(bare!=0)+(extra!=0);
    vector<int> ids;
    for (int i=0;i<int(pairs.size());++i)
        if (pairs[i].cost+(target-1)*pairs[0].cost<=budget) ids.push_back(i);
    auto search=[&](auto&& self,const vector<int>& list,int t,int left)->void {
        ++count.visits[t];
        if(!t) {
            // Two omitted groups, no remaining marked budget on the base.
            assert(order==11 && !bare && !extra && left==0);
            return;
        }
        for (int i:list) {
            Pair p=pairs[i];
            if (t*p.cost>left) break;
            bool ok=true;
            EACH(j,all) {
                deg[j]+=int(p.a>>j&1)+int(p.b>>j&1);
                repeated[j]+=int((p.a&p.b)>>j&1);
                if (deg[j]>12||repeated[j]+wt(g[j])>6) ok=false;
            }
            if(ok) {
                int excess=0;int caps[5]={14,13,12,10,4};
                EACH(j,all) {
                    int budget=caps[max(0,deg[j]-8)];
                    EACH(i,g[j]) budget-=max(0,deg[i]-8);
                    if (budget<0) ok=false;
                    excess+=max(0,deg[j]-8);
                }
                if (excess>24) ok=false;
            }
            if (ok) {
                vector<int> rest;
                for (int j:list)
                    if (j>=i&&compatible(p,pairs[j])) rest.push_back(j);
                self(self,rest,t-1,left-p.cost);
            }
            EACH(j,all) {
                deg[j]-=int(p.a>>j&1)+int(p.b>>j&1);
                repeated[j]-=int((p.a&p.b)>>j&1);
            }
        }
    };
    search(search,ids,target,budget);

}


} // namespace
int main(){
    generate(10,12,restore);
    for(int z:{11,12}) for(int b=0;b<=z-10;++b) {
        auto& c=counts[z][b];
        cout<<"order "<<z<<" bare "<<b<<" visits "<<c.bases
            <<" pairs "<<c.pairs<<" prefixes";
        for(int t=7;t>=0;--t) cout<<' '<<c.visits[t];
        cout<<endl;
    }
    assert(counts[11][0].bases==403 && counts[11][1].bases==21066);
    assert(counts[12][0].bases==8 && counts[12][1].bases==8 && counts[12][2].bases==12170);
    assert(counts[11][0].visits[0]==3);
}
