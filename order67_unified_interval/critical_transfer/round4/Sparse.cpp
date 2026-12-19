// K4-free graphs whose complement in the vertex set induces no triangle.
// See Sparse.md. Enumeration may repeat isomorphism types.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;

namespace {
constexpr int MAXN = 15;
int n, all, lowerTri, deg[MAXN], g[MAXN];
long long sequences, nodes, verified;
inline int sizeOf(int x) { return __builtin_popcount(x); }
#define FOR(i,set) for(int i, rest##i=(set); rest##i && ((i=__builtin_ctz(rest##i)),true); rest##i&=rest##i-1)

int edges(int mask) {
    int twice=0;
    FOR(i,mask) twice+=sizeOf(g[i]&mask);
    return twice/2;
}

int head[MAXN], red[MAXN], tri[500], numTri;
bool conflict(int x,int y) {
    int u=head[x],v=head[y];
    if(u<0 || v<0 || (red[x]>>y&1)) return false;
    return !(g[x]>>v&1) && !(g[y]>>u&1);
}

// Positive witnesses only. The separate check below uses only g and head.
bool orient(int k) {
    while(k<numTri) {
        bool hit=false;
        FOR(i,tri[k]) if(red[i]&tri[k]) { hit=true; break; }
        if(!hit) break;
        ++k;
    }
    if(k==numTri) return true;
    int z=tri[k];
    FOR(i,z) if(head[i]<0) {
        FOR(j,z^(1<<i)) {
            if(red[i]&red[j]) continue;
            head[i]=j;
            red[i]|=1<<j;
            red[j]|=1<<i;
            bool ok=true;
            FOR(x,g[i]) if(conflict(i,x)) { ok=false; break; }
            if(ok && orient(k+1)) return true;
            red[i]^=1<<j;
            red[j]^=1<<i;
            head[i]=-1;
        }
    }
    return false;
}
void check(int t) {
    if(t<lowerTri) return;
    numTri=0;
    for(int i=0;i<n;i++) {
        assert(sizeOf(g[i])==deg[i]);
        head[i]=-1;
        red[i]=0;
        FOR(j,g[i]&((1<<i)-1)) FOR(x,g[j]&g[i]&((1<<j)-1))
            tri[numTri++]=(1<<i)|(1<<j)|(1<<x);
    }
    assert(t==numTri);
    assert(orient(0));
    int chosen[MAXN]={};
    for(int i=0;i<n;i++) if(head[i]>=0) {
        assert(g[i]>>head[i]&1);
        chosen[i]|=1<<head[i];
        chosen[head[i]]|=1<<i;
    }
    for(int i=0;i<n;i++) FOR(j,g[i]) {
        int neighbours=g[i]&g[j];
        if(chosen[i]>>j&1) {
            assert(!(neighbours&chosen[i]&chosen[j]));
        } else {
            assert(!(neighbours&~(chosen[i]|chosen[j])));
            if(head[i]<0 || head[j]<0) continue;
            int q=(1<<i)|(1<<j)|(1<<head[i])|(1<<head[j]);
            bool ok=false;
            FOR(x,q) FOR(y,q&g[x]) if(g[y]&g[x]&q) ok=true;
            assert(ok);
        }
    }
    ++verified;
}

// All subsequent edges lie within 'pending'. A full star in a link
// or an empty link allows deleting that vertex and then extending.
bool viable(int k,int pending,int t) {
    int upper=t;
    for(int i=0;i<=k;i++) {
        int q=sizeOf(g[i]&pending);
        if(q<=1) {
            int b=edges(g[i]);
            if(!b) return false;
            if(b==deg[i]-1) {
                FOR(y,g[i]) if(sizeOf(g[i]&g[y])==b) return false;
            }
        } else {
            if(deg[i]==3 && edges(g[i])>1) return false;
            upper+=q*q/4;
        }
    }
    int r=sizeOf(pending);
    if(upper+(r/3)*((r+1)/3)*((r+2)/3)<lowerTri) return false;
    for(int i=k+1;i<n;i++) {
        int b=edges(g[i]);
        if((!b && deg[i]==sizeOf(g[i])) || (deg[i]==3 && b>=2)) return false;
    }
    return true;
}

vector<int> choices[1<<MAXN][MAXN+1];
void rows(int k,int filled,int t) {
    ++nodes;
    if(k==n) { check(t); return; }
    int first=(1<<(k+1))-1;
    int prev=g[k],r=deg[k]-sizeOf(prev),available=all&~(first|filled);
    if(r<0 || sizeOf(available)<r) return;
    int must=0,mask=0;
    for(int j=k+1;j<n;j++) {
        int remain=deg[j]-sizeOf(g[j]);
        if(remain>sizeOf(available&~(1<<j))+1) return;
        if(remain && remain==sizeOf(available)) must|=1<<j;
        if(j>k+1 && deg[j]==deg[j-1] && g[j]==g[j-1]) mask|=1<<j;
    }
    if(sizeOf(must)>r) return;
    for(int v:choices[available^must][r-sizeOf(must)]) {
        int w=v|must;
        // Lexicographically maximal adjacency matrix among equal-degree
        // permutations. A smaller row index is read first.
        if(w&mask&~(w<<1)) continue;
        bool ok=true;
        for(int j=k-1;j>=0 && deg[j]==deg[k];j--) {
            int dif=(g[j]^(w|prev))&~((1<<j)|(1<<k));
            if(dif && (w|prev)&(dif&-dif)) { ok=false; break; }
        }
        if(!ok) continue;
        int t2=t,fl=filled;
        FOR(x,w) {
            int common=g[x]&prev;
            if(sizeOf(common)>=2 && edges(common)) { ok=false; break; }
            t2+=sizeOf(common);
            if(sizeOf(g[x])+1==deg[x]) fl|=1<<x;
        }
        if(!ok) continue;
        g[k]=w|prev;
        FOR(x,w) g[x]|=1<<k;
        if(viable(k,all&~(first|fl),t2)) rows(k+1,fl,t2);
        FOR(x,w) g[x]^=1<<k;
        g[k]=prev;
    }
}

void degrees(int k,int sum,int hi) {
    if(k==n) {
        if(!sum) { ++sequences; rows(0,0,0); }
        return;
    }
    int lo=max(3,(sum+n-k-1)/(n-k));
    for(int i=lo;i<=min(hi,sum-3*(n-k-1));i++) {
        deg[k]=i;
        degrees(k+1,sum-i,i);
    }
}
}

int main() {
    cout<<"n m min_triangles sequences nodes verified"<<endl;
    for(n=4;n<=MAXN;n++) {
        all=(1<<n)-1;
        for(int i=n==4?0:(1<<(n-1));i<=all;i+=2) {
            for(int j=i;;j=(j-1)&i) {
                choices[i][sizeOf(j)].push_back(j);
                if(!j) break;
            }
        }
        for(int m=(3*n+1)/2;m<=min(n*(n-1)/2,n<=12?25:23);m++) {
            lowerTri=n==12?max(0,4*m-88): (m==25?12:0);
            sequences=nodes=verified=0;
            degrees(0,2*m,n-1);
            cout<<n<<' '<<m<<' '<<lowerTri<<' '<<sequences<<' '
                <<nodes<<' '<<verified<<endl;
        }
    }
}
