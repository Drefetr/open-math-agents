// A 25-vertex internal set, 42 exterior vertices. See Contact.md.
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
        need[5]-=bare;
        if(!bare)need[7]=14;  // a six of cost 11 requires a fourth contact to extend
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
int main() {
    cout<<"B,q0,q1,q2,q3,q4plus,Klower\n";
    for(int B:{0,1}) {
        Search search(B);
        int count=0, after=0, left=0, low=999;
        // Include every clipped population with Klower <= 101-2B.
        for(int n=0;n<=27;n++)for(int a=0;a<=n;a++)for(int b=0;b<=n-a;b++) {
            int c=n-a-b;
            for(int d=0;d<=42-n;d++) {
                int other=42-n-d;
                int K=b+2*c+3*d+4*other;
                if(K>101-2*B)continue;
                count++;
                if(!B && 3*d>25*(27-n))continue;
                if(B && n==27 && d)continue;
                ++after;
                if(!search.possible({a,b,c,0})||!search.possible({a,b,c,d}))continue;
                cout<<B<<','<<a<<','<<b<<','<<c<<','<<d<<','<<other<<','<<K<<'\n';
                low=min(low,K);
                ++left;
            }
        }
        cerr<<"B="<<B<<" before/after triples/after recurrence "<<count<<' '
            <<after<<' '<<left<<" K >= "<<low<<endl;
        assert(low>=100-2*B);
    }
}
