// Independent lower bounds for contact sums. Usage: Audit n f4 f5 f6 f7 f8
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <iterator>
#include <string>
#include <vector>

using namespace std;
using Counts = array<int,4>;

struct Audit {
    int n;
    array<int,14> floor{};
    vector<signed char> memo;
    vector<Counts> options[8][22][4];

    Audit(int order, array<int,5> costs) : n(order),memo(92*105*28*(n+1)) {
        copy(costs.begin(),costs.end(),floor.begin()+4);
        // Neighbours form an independent set, both alone and together
        // with the fixed prefix. Test their cheapest subsets in order.
        for(int s=0;s<8;++s) for(int w=floor[s];w<=3*s;++w) {
            for(int a=0;a<=13-s;++a) for(int b=0;b<=13-s-a;++b)
            for(int c=0;c<=13-s-a-b;++c) for(int d=0;d<=13-s-a-b-c;++d) {
                Counts h{a,b,c,d};
                int t=0,u=0;
                bool allowed=true;
                for(int j=0;j<4;++j) for(int k=0;k<h[j];++k) {
                    ++t;
                    u+=j;
                    if(u<floor[t] || u+w<floor[t+s]) allowed=false;
                }
                if(allowed) for(int i=0;i<4 && t+i<=13;++i)
                    options[s][w][i].push_back(h);
            }
        }
    }

    bool possible(Counts p,int s,int w) {
        if(w<floor[s]) return false;
        if(s==8) return true;
        // Rank the prefix (s,w) and first two counts triangularly.
        int pair=p[0]+p[1], prefix=(3*s*s-s)/2+w;
        assert(0<=prefix && prefix<92 && pair<=13 && p[2]<=27 && p[3]<=n);
        int key=prefix*105+pair*(pair+1)/2+p[0];
        signed char& mark=memo[(key*28+p[2])*(n+1)+p[3]];
        if(!mark) mark=test(p,s,w) ? 1 : -1;
        return mark==1;
    }

    // The population p is any induced subgraph avoiding a common
    // independent set of size s and contact sum w.
    bool test(Counts p,int s,int w) {
        const int ramsey[]={0,1,3,6,9,14,18,23,28};
        // Prefix sums of the cheapest vertices through the last threshold.
        int num=0, price[29]={};
        for(int i=0;i<4;++i) for(int j=0;j<p[i] && num<28;++j) {
            price[num+1]=price[num]+i;
            ++num;
        }
        if(!num) return true;
        for(int t=1;s+t<=8 && ramsey[t]<=num;++t) {
            int r=ramsey[t];
            if(w+price[r]-price[r-t]<floor[s+t]) return false;
        }
        if(p[3] && !possible({p[0],p[1],p[2],0},s,w)) return false;
        vector<Counts> rows[4];
        for(int i=0;i<4;++i) if(p[i]) {
            for(Counts h:options[s][w][i]) {
                Counts q=p;
                --q[i];
                for(int j=0;j<4;++j) q[j]-=h[j];
                if(*min_element(q.begin(),q.end())>=0 && possible(q,s+1,w+i))
                    rows[i].push_back(h);
            }
            if(rows[i].empty()) return false;
        }
        // Adjacent vertices have disjoint open neighbourhoods.
        bool changed;
        do {
            changed=false;
            for(int i=0;i<4;++i) if(p[i]) {
                auto fits=[&](Counts h) {
                    for(int j=0;j<4;++j) if(h[j]) {
                        auto reverse=[&](Counts k) {
                            if(!k[i]) return false;
                            for(int u=0;u<4;++u) if(h[u]+k[u]>p[u]) return false;
                            return true;
                        };
                        if(none_of(rows[j].begin(),rows[j].end(),reverse)) return false;
                    }
                    return true;
                };
                vector<Counts> good;
                copy_if(rows[i].begin(),rows[i].end(),back_inserter(good),fits);
                if(good.empty()) return false;
                if(good.size()!=rows[i].size()) {
                    rows[i].swap(good);
                    changed=true;
                }
            }
        } while(changed);
        // Mantel's bound and signed crossing counts, on every nonempty
        // subset of the four weight classes.
        for(int mask=1;mask<=15;++mask) {
            int balance=0,twice=0,size=0;
            for(int i=0;i<4;++i) if(p[i]) {
                bool inside=(mask>>i)&1;
                int least=100,internal=100;
                for(Counts h:rows[i]) {
                    int yes=0,no=0;
                    for(int j=0;j<4;++j) ((mask>>j&1)?yes:no)+=h[j];
                    least=min(least,inside ? no : -yes);
                    internal=min(internal,yes);
                }
                balance+=p[i]*least;
                if(inside) {
                    size+=p[i];
                    twice+=p[i]*internal;
                }
            }
            if(balance>0 || twice>size*size/2) return false;
        }
        return true;
    }

    void run() {
        vector<int> best(n+1,1000);
        for(int a=0;a<=min(n,13);++a) for(int b=0;b<=min(n,13)-a;++b)
        for(int c=0;c<=min(n,27)-a-b;++c) {
            // Restrict to a subset of the threes. A first failure
            // rules out every larger population with the same a,b,c.
            for(int d=0;a+b+c+d<=n;++d) {
                if(!possible({a,b,c,d},0,0)) break;
                int& value=best[a+b+c+d];
                value=min(value,b+2*c+3*d);
            }
        }
        // Every vertex omitted from the four classes costs at least four.
        for(int i=1;i<=n;++i) best[i]=min(best[i],best[i-1]+4);
        for(int i=0;i<=n;++i) cout<<(i?" ":"")<<best[i];
        cout<<"\n";
    }
};

int main(int argc,char**argv) {
    if(argc!=7) return 2;
    int n=stoi(argv[1]);
    array<int,5> costs;
    for(int i=0;i<5;++i) costs[i]=stoi(argv[i+2]);
    if(n<0 || n>39 || costs[1]<6 || costs[4]<17 || *min_element(costs.begin(),costs.end())<0)
        return 2;
    Audit(n,costs).run();
}
