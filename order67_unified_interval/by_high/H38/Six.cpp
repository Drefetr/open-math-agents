// An independent test of the contact sum on forty exterior vertices.
// Only the independent five and six costs enter the search.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using Counts = array<int,4>;

struct Search {
    int six;
    map<array<int,6>,bool> memo;
    vector<Counts> options[6][16][4];

    int floor(int s) const { return s==5 ? 7 : s==6 ? six : 0; }

    explicit Search(int bound):six(bound) {
        for(int s=0;s<6;++s) for(int w=0;w<=3*s;++w) for(int i=0;i<4;++i) {
            int cap=13-max(i,s);
            for(int a=0;a<=cap;++a) for(int b=0;b<=cap-a;++b)
            for(int c=0;c<=cap-a-b;++c) for(int d=0;d<=cap-a-b-c;++d) {
                Counts h{a,b,c,d};
                int t=s,u=w;
                bool allowed=true;
                for(int j=0;j<4;++j) for(int k=0;k<h[j];++k) {
                    ++t;
                    u+=j;
                    if(u<floor(t)) allowed=false;
                }
                if(allowed) options[s][w][i].push_back(h);
            }
        }
    }

    // The population p misses a fixed independent set of size s and cost w.
    bool possible(Counts p,int s,int w) {
        if(w<floor(s)) return false;
        if(s==6) return true;
        auto [it,fresh]=memo.emplace(array<int,6>{p[0],p[1],p[2],p[3],s,w},false);
        if(!fresh) return it->second;
        // R(3,t) by the elementary upper recursion, using R(3,4)<=9.
        const int ramsey[]={0,1,3,6,9,14,20};
        int n=0;
        for(int i=0;i<4;++i) {
            n+=p[i];
            for(int t:{5,6})
                if(t>s && n>=ramsey[t-s] && w+i*(t-s)<floor(t)) return false;
        }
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
        // At a genuine edge, the open neighbourhoods are disjoint.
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
        // Count every cross edge with opposite signs at its two ends.
        for(int mask=1;mask<15;++mask) {
            int balance=0;
            for(int i=0;i<4;++i) if(p[i]) {
                int least=100;
                for(Counts h:rows[i]) {
                    int cross=0;
                    for(int j=0;j<4;++j)
                        if(((mask>>i)^(mask>>j))&1) cross+=h[j];
                    least=min(least, (mask>>i&1) ? cross : -cross);
                }
                balance+=p[i]*least;
            }
            if(balance>0) return false;
        }
        return it->second=true;
    }

    int test(int cap) {
        int tested=0;
        for(int a=0;a<=40;++a) for(int b=0;b<=40-a;++b)
        for(int c=0;c<=40-a-b;++c) {
            // The last class, with k>=4, costs at least four. Discard it
            // and restrict the threes to the smallest count still needed.
            int d=max(0,160-4*a-3*b-2*c-cap);
            if(a+b+c+d>40) continue;
            ++tested;
            if(possible({a,b,c,d},0,0)) {
                cerr<<"unresolved "<<a<<" "<<b<<" "<<c<<" "<<d<<"\n";
                return 1;
            }
        }
        cout<<"five 7 six "<<six<<" profiles "<<tested<<" implies K >= "<<cap+1<<"\n";
        return 0;
    }
};
int main() {
    if(Search(13).test(100)) return 1;
    return Search(14).test(101);
}
