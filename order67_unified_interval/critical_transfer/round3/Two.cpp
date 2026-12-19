// Adapted from pure_neighbourhoods/round3/Contact.cpp at 48cb507.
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
    int need[9]={0,0,0,0,0,5,10,14,17};
    vector<Hist> nbr[4][8][25];
    unordered_map<long long,bool> cache;

    // The prefix and any subset of this independent neighbourhood must pass.
    bool independent(Hist p,int t,int w) const {
        for(int i=1;i<=min(8-t,sizeOf(p));i++)
            if(w+cheapest(p,i)<need[t+i])return false;
        return true;
    }
    Search() {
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
// Neighbourhoods at EVERY one-contact vertex, with no minimum degree assumption.
void ones(Search& s, Hist p) {
    int n=0;
    for(auto h:s.nbr[1][0][0]){
        Hist q=p;
        --q[1];
        for(int i=0;i<4;i++) q[i]-=h[i];
        if(*min_element(q.begin(),q.end())<0) continue;
        if(!s.possible(q,1,1) || !s.possible(q)) continue;
        ++n;
        for(int x:p) cout<<x<<',';
        cout<<42-sizeOf(p)<<','<<h[1]<<','<<h[2]<<','<<h[3]<<'\n';
        if(p[1]==5) assert(h[1]==2 && h[2]==4 && h[3]==0);
        else if(p[1]==6) assert(!h[1] || (h[1]>=3 && h[2]<=2));
        else assert(p[1]==7 && (!h[1] || h[1]>=4));
    }
    assert(n);
}
int main(){
    Search search;
    int count=0, left=0, few=0;
    cout<<"q0,q1,q2,q3,q4plus,h1,h2,h3\n";
    for(int n=0;n<=27;n++)for(int a=0;a<=n;a++)for(int b=0;b<=n-a;b++){
        int c=n-a-b;
        for(int d=0;d<=42-n;d++){
            int other=42-n-d;
            if(b+2*c+3*d+4*other>97)continue;
            ++count;
            if(!search.possible({a,b,c,0})||!search.possible({a,b,c,d}))continue;
            ++left;
            if(n<=22)continue;
            ++few;
            assert(a==0 && b>=5 && b<=7);
            ones(search,{a,b,c,d});
        }
    }
    assert(count==43426 && left==57 && few==4);
    cerr<<"B=2 before/after recurrence/with N<20 "<<count<<' '<<left<<' '<<few<<endl;
}
