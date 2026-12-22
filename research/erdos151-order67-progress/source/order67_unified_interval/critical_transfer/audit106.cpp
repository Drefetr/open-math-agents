// Independent sweep of the 106-edge profiles, using the original C++
// colouring and submask calculation as opposed to check106.py's bitsets.
// Copy the colouring routine from patterns.cpp without its row generator.
#include <array>
#include <bitset>
#include <cassert>
#include <fstream>
#include <iostream>
#include <vector>
#include <algorithm>
using namespace std;
#ifdef NDEBUG
#error Enable assertions
#endif

int pc(int x) {return __builtin_popcount(x);}
struct Choice {int mask, base, limit;};
int n,g[10],p[10],t;
vector<Choice> choices;

// A bit in u corresponds to a free edge. Every other edge must be blue.
void lock_sets(){
    vector<pair<int,int>> E;
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(g[i]>>j&1)E.emplace_back(i,j);
    assert(E.size()==unsigned(t)&&t<=16);
    int N=1<<t;
    vector<int> ok(N);
    for(int s=0;s<(1<<n);s++){
        int ones=0,free=0,k=0;
        for(auto [x,y]:E){
            if((s>>x&1)!=(s>>y&1))free|=1<<k;
            else if(!(s>>x&1))ones|=1<<k;
            k++;
        }
        int z=free;
        while(true){ok[z|ones]=1;if(!z)break;z=(z-1)&free;}
    }
    for(int b=0;b<t;b++)for(int z=0;z<N;z++)if(z>>b&1)ok[z]&=ok[z^(1<<b)];
    choices.clear();
    for(int x=0;x<(1<<n);x++){
        int u=N-1,c=0;
        for(int i=0;i<n;i++)if(x>>i&1)c+=7-p[i];
        for(int j=0;j<t;j++)if(x>>E[j].first&1&&x>>E[j].second&1)u^=1<<j;
        if(!ok[u])continue;
        int maxcap=(pc(x)<=4||t-pc(u)<=3)?27:21;

        bool prev=false;
        for(auto W:choices)if((x&W.mask)==W.mask){prev=true;break;}
        if(!prev)choices.push_back({x,c,maxcap});
    }
}
#include <tuple>
#include <set>

int main(int argc, char **argv) {
    assert(argc == 2);
    ifstream links("links19.txt"), frontier("frontier.csv"), rows(argv[1]);
    set<tuple<int,int,int>> wanted;
    string header;
    getline(frontier, header);
    int a,b,F,j,k,E,flag;
    char c;
    while(frontier>>a>>c>>b>>c>>F>>c>>j>>c>>k>>c>>t>>c>>E>>c>>flag)
        if(b+2*F==20) wanted.emplace(j,k,t);
    int index=-1,id,nn,m,f,low,five=0,tried=0,kept106=0;
    while(rows>>id>>nn>>t>>m>>f>>low){
        if(nn!=10 || low>106 || !wanted.count({pc(m)-pc(f),pc(f),t})) continue;
        ++tried;
        if(index!=id){
            assert(id>index);
            while(index<id){
                assert(links>>n);
                for(int u=0;u<n;u++) assert(links>>g[u]);
                index++;
            }
            assert(n==10);
            five=0;
            for(int u=0;u<n;u++){
                p[u]=pc(g[u]);
                if(p[u]==5) five|=1<<u;
            }
            lock_sets();
        }
        int s=pc(m)+pc(f), D=28+s-2*t;
        int d=max(26+t-s<=35?3:1,4-D);
        bool ok=true;
        for(auto q:choices){
            int rest=1023^q.mask;
            int z=rest&(~m|(five&~f)), old;
            do{
                old=z;
                for(int u=0;u<10;u++)
                    if((rest>>u&1) && pc(g[u]&old)>(f>>u&1)) z|=1<<u;
            }while(old!=z);
            int cost=pc(z&m)+pc(z&f);
            for(int u=0;u<10;u++) if(z>>u&1) cost+=7-p[u];
            int room=18-s;
            bool support=cost<=room;
            support |= cost+d<=room+min(pc(z),4+D);
            support |= cost+max(2*d-2,6-D)<=room+min(2*pc(z),8+D);
            if(!support){ok=false;break;}
        }
        if(ok){
            ++kept106;
            assert(m==1023 && f==0 && t==15);
        }
    }
    assert(rows.eof() && tried==4987 && kept106==175);
    cout<<"Checked "<<tried<<" labelled rows, retained "<<kept106<<endl;
    return 0;
}
