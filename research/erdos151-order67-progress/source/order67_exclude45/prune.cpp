// Sound partial-graph prune for geng: every current vertex neighbourhood
// must be an induced subgraph of an admissible 8- or 9-vertex link.
// Uses only the sorted internal degree sequence invariant (false positives
// are allowed; no valid residual is ever pruned).
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <string>
#include <unordered_set>
#include <vector>
#include <cstdio>
using namespace std;
using Sig=uint64_t;
static unordered_set<Sig> seqAll, sigAll;
static bool ready=false;

static int parseSmall(const string &line, int *A){
    int m=line[0]-63;
    for(int i=0;i<12;i++) A[i]=0;
    Sig code=0; int idx=0; int total=m*(m-1)/2;
    for(int q=1;q<(int)line.size()&&idx<total;q++){
        int v=line[q]-63;
        for(int b=5;b>=0&&idx<total;b--,idx++)
            if(v>>b&1) code|=Sig(1)<<idx;
    }
    idx=0;
    for(int i=0;i<m;i++)for(int j=0;j<i;j++,idx++)
        if(code>>idx&1){ A[i]|=1<<j; A[j]|=1<<i; }
    return m;
}
static Sig subHash12(int mask, const int *A){
    int d[12], ds[10];
    for(int v=0;v<12;v++) d[v]=__builtin_popcount((unsigned)(A[v]&mask));
    Sig desc[12]; int cnt=0;
    for(int v=0;v<12;v++) if(mask>>v&1){
        int m=0, nb=A[v]&mask;
        for(int w=0;w<12;w++) if(nb>>w&1) ds[m++]=d[w];
        for(int i=1;i<m;i++){int x=ds[i],r=i-1;while(r>=0&&ds[r]>x){ds[r+1]=ds[r];r--;}ds[r+1]=x;}
        Sig packed=0;
        for(int i=0;i<m;i++) packed|=(Sig)ds[i]<<(4*i);
        desc[cnt++]=((Sig)d[v]<<36)|packed;
    }
    for(int i=1;i<cnt;i++){Sig x=desc[i];int r=i-1;while(r>=0&&desc[r]>x){desc[r+1]=desc[r];r--;}desc[r+1]=x;}
    Sig h=1469598103934665603ULL;
    for(int i=0;i<cnt;i++){h^=desc[i];h*=1099511628211ULL;}
    return h;
}
static Sig seqKeyM(int mask, const int *A, int m){
    int ds[10], c=0;
    for(int v=0;v<m;v++) if(mask>>v&1) ds[c++]=__builtin_popcount((unsigned)(A[v]&mask));
    for(int i=1;i<c;i++){int x=ds[i],r=i-1;while(r>=0&&ds[r]>x){ds[r+1]=ds[r];r--;}ds[r+1]=x;}
    Sig key=(Sig)c<<36;
    for(int i=0;i<c;i++) key |= (Sig)ds[i] << (4*i);
    return key;
}
static void init(){
    if(ready) return;
    ready=true;
    for(const char *fn : {"links8.g6","links9.g6"}){
        // load tables
        ifstream in(fn);
        if(!in.good()) return; // should not happen
        string line; int A[12];
        while(getline(in,line)){
            if(line.empty()) continue;
            int m=parseSmall(line,A);
            int ed=0; bool good=true;
            for(int i=0;i<m;i++){int dg=__builtin_popcount((unsigned)A[i]); if(dg<2)good=false; ed+=dg;}
            if(!good||ed<20) continue;
            bool near=false;
            for(int mask=0;mask<(1<<(m-1));mask++){
                int internal=0;
                for(int i=0;i<m&&internal<=1;i++)for(int j=i+1;j<m;j++)
                    if((A[i]>>j&1)&&(((mask>>i)^(mask>>j))&1)==0) internal++;
                if(internal<=1){near=true;break;}
            }
            if(near) continue;
            for(int sub=0;sub<(1<<m);sub++){
                seqAll.insert(seqKeyM(sub,A,m));
                sigAll.insert(subHash12(sub,A));
            }
        }
    }
    fprintf(stderr,"PRUNE tables %zu %zu\n",seqAll.size(),sigAll.size());
}

extern "C" int mypreprune(void *gv, int n, int maxn);
extern "C" int myprune(void *gv, int n, int maxn){
    return mypreprune(gv,n,maxn);
}

extern "C" int mypreprune(void *gv, int n, int maxn){
    (void)maxn;
    static int calls=0, rej=0;
    if(++calls==1) fprintf(stderr,"PRUNE first call n=%d\n",n);
    if(!ready) init();
    if(seqAll.empty()) return 0;
    const unsigned int *g=(const unsigned int*)gv;
    int A[12]={};
    for(int i=0;i<n;i++){
        unsigned int raw=g[i];
        unsigned int m=0;
        for(int v=0;v<n;v++) if(raw & (1u<<(31-v))) m|=1u<<v;
        A[i]=(int)m;
    }
    // current adjacency among first n vertices (symmetric in nauty format)
    // edge codegree cannot exceed 5 in the final residual
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if(A[i]>>j&1){
        if(__builtin_popcount((unsigned)(A[i]&A[j]))>5) return 1;
    }
    for(int i=0;i<n;i++){
        int mask=A[i];
        int ds[10],c=0;
        for(int v=0;v<n;v++) if(mask>>v&1) ds[c++]=__builtin_popcount((unsigned)(A[v]&mask));
        for(int q=1;q<c;q++){int x=ds[q],r=q-1;while(r>=0&&ds[r]>x){ds[r+1]=ds[r];r--;}ds[r+1]=x;}
        Sig key=(Sig)c<<36;
        for(int q=0;q<c;q++) key|=(Sig)ds[q]<<(4*q);
        if(!seqAll.count(key)){ rej++; if(rej==1) fprintf(stderr,"PRUNE first reject n=%d\n",n); return 1; }
        if(!sigAll.count(subHash12(mask,A))){ rej++; if(rej==1) fprintf(stderr,"PRUNE first reject sig n=%d\n",n); return 1; }
    }
    return 0;
}

