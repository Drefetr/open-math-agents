// Recurrence from pure_neighbourhoods/round3/Contact.cpp at 48cb507.
// New safe-set floors, exact cut scan and diameter test below.
// A 25-vertex internal set, 42 exterior vertices. See Recurrence.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <unordered_map>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
using Hist = array<int,4>;  // counts at 0,1,2,3 contacts
constexpr int R[] = {0,1,3,6,9,14,18,23,28};

int sizeOf(Hist p) { return p[0]+p[1]+p[2]+p[3]; }
int cheapest(Hist p,int n) {
    int v=0;
    for(int i=0;i<4;i++) {
        int y=min(n,p[i]);
        n-=y;
        v+=i*y;
    }
    assert(!n);
    return v;
}
struct Search {
    int need[9]={0,0,0,0,0,7,11,13,18};
    vector<Hist> nbr[4][8][25];
    unordered_map<long long,bool> cache;

    // The prefix and any subset of this independent neighbourhood must pass.
    bool independent(Hist p,int t,int w) const {
        for(int i=1;i<=min(8-t,sizeOf(p));i++)
            if(w+cheapest(p,i)<need[t+i])return false;
        return true;
    }
    explicit Search(int bare) {
        need[5] = bare ? min(6,8-bare) : 7;
        need[6] = 12-bare;
        need[7] = bare<=1 ? 15 : (bare==2 ? 14 : 11);
        need[8] = bare<=2 ? 19-bare : 17;
        for(int v=0;v<=3;v++)for(int t=0;t<8;t++)for(int w=need[t];w<=3*t;w++) {
            auto& list=nbr[v][t][w];
            for(int a=0;a<=13-v;a++)for(int b=0;b<=13-v-a;b++)
                for(int c=0;c<=13-v-a-b;c++)for(int d=0;d<=13-v-a-b-c;d++) {
                    Hist h={a,b,c,d};
                    if(independent(h,0,0)&&independent(h,t,w)) list.push_back(h);
                }
            reverse(list.begin(),list.end());
        }
    }
    bool possible(Hist p,int t=0,int w=0) {
        if(w<need[t])return false;
        if(independent(p,t,w))return true;
        for(int i=1;i<=8-t;i++)if(sizeOf(p)>=R[i]) {
            if(w+cheapest(p,R[i])-cheapest(p,R[i]-i)<need[t+i])return false;
        }
        long long key=25*t+w;
        for(int x:p)key=key*43+x;
        if(auto j=cache.find(key);j!=cache.end())return j->second;
        for(int v=0;v<4;v++)if(p[v]) {
            bool ok=false;
            for(auto h:nbr[v][t][w]) {
                if(2*h[v]>p[v])continue;  // minimum degree within its class
                Hist q=p;
                --q[v];
                for(int i=0;i<4;i++)q[i]-=h[i];
                if(*min_element(q.begin(),q.end())<0)continue;
                if(possible(q,t+1,w+v)){ok=true;break;}
            }
            if(!ok)return cache[key]=false;
        }
        return cache[key]=true;
    }
};
// Actual exterior neighbourhood in G. It is safe. After its removal,
// the nonneighbours of the root still admit the comparison recursion.
bool diameter(Search &s, Hist p, int other, int extra, int v) {
    if (!p[v]) return true;
    for (Hist h:s.nbr[v][0][0]) {
        Hist rem=p;
        --rem[v];
        for (int i=0;i<=3;i++) rem[i]-=h[i];
        if (*min_element(rem.begin(),rem.end())<0) continue;
        int r=min(other,13-v-sizeOf(h));
        int upper=cheapest(h,sizeOf(h))+4*r+min(extra,9*r);
        if (sizeOf(h)+r+v<6 || upper<25-13*v) continue;
        if (s.possible(rem,1,v)) return true;
    }
    return false;
}
int main() {
    cout<<"B,K,k0,k1,k2,k3,k4plus\n";
    for (int B=0;B<=3;B++) {
        Search s(B);
        int lo=999,after=999,count=0,front=0;
        int cap=B<2?22:27;
        for (int n=0;n<=cap;++n) for (int a=0;a<=n;++a) for (int b=0;b<=n-a;++b) {
            int c=n-a-b;
            if (!s.possible({a,b,c,0})) continue;
            for (int d=0;d<=42-n;++d) {
                Hist p={a,b,c,d};
                int other=42-n-d, lower=b+2*c+3*d+4*other;
                if (lower>109-2*B || !s.possible(p)) continue;
                lo=min(lo,lower);
                for (int K=lower;K<=min(109-2*B,lower+9*other);K++) {
                    if (B==2 && K<=97) {
                        ++front;
                        cerr<<"B2 preliminary "<<a<<" "<<b<<" "<<c<<" "<<d<<" "<<other<<" K="<<K<<endl;
                    }
                    if (!diameter(s,p,other,K-lower,0) || !diameter(s,p,other,K-lower,1)) continue;
                    after=min(after,K);
                    ++count;
                    cout<<B<<','<<K<<','<<a<<','<<b<<','<<c<<','<<d<<','<<other<<'\n';
                }
            }
        }
        cerr<<"B="<<B<<" recurrence minimum "<<lo<<" after diameter "<<after
            <<" populations "<<count<<endl;
        if (!B) assert(lo>=104);
        if (B==1) assert(lo>=100);
        if (B==2) assert(front==3 && after>=98);
    }
}
