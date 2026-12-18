// Order 24. Run from critical_transfer with the labelled output of patterns.cpp.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
int pc(int x){return __builtin_popcount(x);}

namespace cascade {
constexpr int bound = 108;
using Byte = uint8_t;
struct Link {
    int n, t, adj[10], weak = 0;
    vector<int> locks;
};
Link links[934];
int bit(int x,int j){return (x>>j)&1;}
int first(int x){assert(x);return __builtin_ctz(x);}

// Bit e of a colouring is one for red. Start with colourings admitting
// spokes, then AND over submasks to allow arbitrary colours off the lock.
void prescriptions(Link& l){
    vector<pair<int,int>> edges;
    for(int i=0;i<l.n;i++)for(int j=0;j<i;j++)
        if(bit(l.adj[i],j))edges.emplace_back(i,j);
    int total=1<<l.t;
    vector<Byte> good(total);
    for(int s=0;s<(1<<l.n);s++){
        int red=0,free=0,k=0;
        for(auto [i,j]:edges){
            if(bit(s,i)!=bit(s,j))free|=1<<k;
            else if(!bit(s,i))red|=1<<k;
            k++;
        }
        for(int q=free;;q=(q-1)&free){
            good[red|q]=1;
            if(!q)break;
        }
    }
    for(int k=0;k<l.t;k++)for(int q=0;q<total;q++)
        if(bit(q,k))good[q]&=good[q^(1<<k)];
    for(int x=0;x<(1<<l.n);x++){
        int free=total-1,k=0;
        for(auto [i,j]:edges){
            if(bit(x,i)&&bit(x,j))free^=1<<k;
            k++;
        }
        if(good[free]&&none_of(l.locks.begin(),l.locks.end(),
                              [x](int y){return (x&y)==y;}))l.locks.push_back(x);
    }
}

void read_links(){
    int n,t,g[10];
    ifstream in("links19.txt");
    for(auto &l:links){
        assert(in>>n && 8<=n && n<=10);
        l.n=n; t=0;
        for(int j=0;j<n;j++){
            assert(in>>g[j] && g[j]>=0 && g[j]<(1<<n) && !bit(g[j],j));
            l.adj[j]=g[j]; t+=pc(g[j]);
        }
        l.t=t/=2;
        for(int j=0;j<n;j++)for(int k=0;k<j;k++){
            assert(bit(g[j],k)==bit(g[k],j));
            if(bit(g[j],k))assert(!(g[j]&g[k]));
        }
        // A cut with at most one uncut edge after dropping j.
        for(int mask=0;mask<(1<<(n-1));mask++){
            int uncut=0,incident[10]={};
            for(int j=0;j<n;j++){
                incident[j]=pc(g[j]&(bit(mask,j)?mask:~mask));
                uncut+=incident[j];
            }
            for(int j=0;j<n;j++)if(uncut/2-incident[j]<=1)l.weak|=1<<j;
        }
        if(n==8)assert(l.weak==255);
        if(t<10||t>16)continue;
        prescriptions(l);
    }
    assert(!(in>>n)&&in.eof());
}

struct State {
    int serial, id, heavy, ten, out;
    Byte cap[10],need[10],common[10];
};
vector<State> states;

// In this part of the link the root has already been lost.
int peel(const Link& l,int area,int out,int ten){
    int lost=out&area;
    while(lost!=area){
        int old=lost;
        for(int q=area^lost;q;q&=q-1){
            int j=first(q);
            if(pc(l.adj[j]&lost)>bit(ten,j))lost|=1<<j;
        }
        if(old==lost)break;
    }
    return lost;
}

struct Limits {int large, path;};
Limits limit(const Link& l,int h,int f,int z){
    int d=l.n, s=pc(h)+pc(f), e=bound-8*d+l.t-s;
    int weight=2*(bound-96)-(d-8)-s, D=28+s-2*l.t;
    int delta=d==10?max(e<=35?3:1,4-D):1;
    int cost=7*pc(z)+pc(h&z)+pc(f&z), twice=0;
    for(int j=0;j<d;j++){
        if(bit(z,j))cost-=pc(l.adj[j]);
        else twice+=pc(l.adj[j]&~z);
    }
    int c=7*d+s-2*l.t-cost;
    bool simple=(twice<=6||d-pc(z)<=4);
    Limits ans{-1,-1};
    // The original and enlarged prescriptions can have different r.
    for(int r=4;r>=0;r--){
        int cross=max(0,r*delta-2*(r*r/3));
        int loss=max((r*delta+1)/2,r*delta-r*(r-1)/2);
        if(d==10){
            cross=max(cross,4*r-D-2*(r*r/3));
            loss=max(loss,4*r-D-r*r/3);
        }
        if(cost+cross>weight+r*pc(z))continue;
        if(pc(z)+r<=4)ans.path=4-pc(z);
        int w=23-d-r;
        if(w<11||(w==11&&(simple||c<22)))continue;
        if(8*w<=2*(e-loss)+c)ans.large=max(ans.large,r);
    }
    return ans;
}

void enumerate_row(int serial,int id,int h,int f){
    const auto &l=links[id];
    int all=(1<<l.n)-1;
    assert((f&h)==f && (h&all)==h && !l.locks.empty());
    // J requires three ten positions with three common positions.
    if(l.n==10){
        assert(28+pc(h)+pc(f)>=2*l.t);
        for(int a=f;a;a&=a-1)for(int b=a&(a-1);b;b&=b-1)
            for(int c=b&(b-1);c;c&=c-1)
                assert(pc(l.adj[first(a)]&l.adj[first(b)]&l.adj[first(c)])<3);
    }
    State v{serial,id,h,f,0,{},{},{}};
    for(int j=0;j<l.n;j++){
        int a=l.adj[j];
        assert(pc(a)<=5);
        v.common[j]=36*pc(a)+6*pc(a&h)+pc(a&f);
    }
    // Cache by the deleted set, not by the starting prescription.
    Limits cache[1024]; bool ready[1024]={};
    for(int keep=h;;keep=(keep-1)&h){
        v.out=all^keep;
        fill(v.cap,v.cap+l.n,10);
        bool ok=true;
        for(int x:l.locks){
            assert(pc(x)>=3);
            int z=peel(l,all^x,v.out,f);
            if(!z)continue;
            if(!ready[z]){
                cache[z]=limit(l,h,f,z);
                ready[z]=true;
            }
            int top=cache[z].large;
            if(pc(x)==3)top=min(top,cache[z].path);
            if(top<0){ok=false;break;}
            for(int q=z;q;q&=q-1){
                int j=first(q);
                v.cap[j]=min<int>(v.cap[j],top);
            }
        }
        if(ok){
            for(int j=0;j<l.n;j++){
                int area=all&~l.adj[j]&~(1<<j);
                v.need[j]=pc(peel(l,area,v.out,f));
            }
            states.push_back(v);
        }
        if(!keep)break;
    }
}

// At key (x,y,c,u,v) and budget b store the largest cap offered
// by any reverse endpoint needing at most b omissions.
int offer[3][3][216][2][2][11];
bool scan(const State& st,bool build){
    const auto &l=links[st.id];
    for(int j=0;j<l.n;j++){
        int x=l.n-8,y=bit(st.heavy,j)+bit(st.ten,j),c=st.common[j];
        int u=bit(st.out,j),v=bit(l.weak,j);
        if(build){
            int *a=offer[y][x][c][v][u];
            for(int k=st.need[j];k<=10;k++)a[k]=max<int>(a[k],st.cap[j]);
        }else if(offer[x][y][c][u][v][st.cap[j]]<st.need[j])return false;
    }
    return true;
}

void solve(const char* path){
    read_links();
    ifstream in(path);
    int serial=0,i,d,t0,h,f,low;
    while(in>>i>>d>>t0>>h>>f>>low){
        assert(0<=i&&i<934 && 105<=low&&low<=bound);
        assert(links[i].n==d && links[i].t==t0);
        enumerate_row(serial++,i,h,f);
    }
    assert(in.eof()&&serial==163443);
    for(int step=0;;step++){
        for(auto& a:offer)for(auto& b:a)for(auto& c:b)
            for(auto& u:c)for(auto& v:u)fill(v,v+11,-1);
        int count[3]={},rows=0,last=-1;
        for(const auto &st:states){
            if(st.serial!=last){rows++;last=st.serial;}
            count[links[st.id].n-8]++;
            scan(st,true);
        }
        cout<<step<<" rows "<<rows<<" states "<<states.size()<<" degrees "
            <<count[0]<<" "<<count[1]<<" "<<count[2]<<endl;
        if(states.empty())break;
        auto end=remove_if(states.begin(),states.end(),
                           [](const State& st){return !scan(st,false);});
        assert(end!=states.end()); // a nonempty fixed point would invalidate the proof
        states.erase(end,states.end());
    }
}
}

int main(int argc,char** argv){
    assert(argc==2);
    cascade::solve(argv[1]);
}
