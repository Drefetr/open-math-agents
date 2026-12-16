// replay.sh extracts the orientation verifier from order67_exclude46.
#include "orientation.hpp"
// Inspect the nonneighbours of v inside the eleven-vertex residual of x.
int main(){
    n=11;
    ios::sync_with_stdio(false); cin.tie(nullptr);
    string line;
    long long total=0, checked=0, unresolved=0;
    while(cin>>line){
        U code=readGraph(line); ++total;
        bool bad=false;
        for(int v=0;v<n;v++){
            int T=((1<<n)-1)^bit(v)^adj[v];
            if(sizeOf(T)!=2 && sizeOf(T)!=3)continue;
            int small=0, isolated=0, end=0;
            for(int p=T;p;p&=p-1){
                int i=__builtin_ctz(p),d=sizeOf(adj[i]);
                if(d<=4)small|=bit(i);
                if(d<=3 && !(adj[i]&T))isolated=1;
                if(d<=5 && (adj[i]&T))end=1;
            }
            if(isolated && end)bad=true;
            for(int p=small;p;p&=p-1){
                int i=__builtin_ctz(p);
                if(small&~(bit(i)|adj[i]))bad=true;
            }
        }
        if(!bad)continue;
        ++checked;
        if(orient(-1,1500)||orient(-1,30000)||orient(-1,3000000))continue;
        cout<<code<<"\n"; ++unresolved;
    }
    check(cin.eof()&&total>0);
    cerr<<total<<" "<<checked<<" "<<unresolved<<"\n";
}
