// Residual checker for the order-22 core exclusion.
// Reads headerless graph6 on N vertices (10, 11 or 12) from stdin.
// Positive witness searches have finite budgets. Failure never discards a graph.
// Default mode (n=12) first applies necessary conditions for the residual of
// an extremal degree-nine pivot in a 22-vertex core with all degrees 8 or 9:
// link-signature extension and the global H/b/s assignment. Graphs failing
// these necessary conditions cannot occur and are not tested further.
// With argument "all", no filter is applied (used for the low-edge universal
// lower-bound scan).
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <unordered_map>
#include <vector>
using namespace std;
using U=__uint128_t;
ostream& operator<<(ostream& out,U value){
    if(value>=10)out<<value/10;
    return out<<int(value%10);
}
static constexpr int NMAX=12;
int n, adj[NMAX], head[NMAX], chosen[NMAX], budget;
struct Triangle {int a,b,c;};
vector<Triangle> triangles;
void check(bool b){if(!b)throw runtime_error("invalid certificate or input");}
int sizeOf(int m){return __builtin_popcount((unsigned)m);}
int bit(int i){return 1<<i;}
bool edge(int i,int j){return adj[i]&bit(j);}
void buildTriangles(){
    triangles.clear();
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(adj[i]&bit(j)){
        for(int m=adj[i]&adj[j];m;m&=m-1)
            triangles.push_back({i,j,__builtin_ctz((unsigned)m)});
    }
}
struct FastInput {
    static const int SZ=1<<20;
    char buf[SZ]; size_t p=0, len=0;
    int getch(){
        if(p>=len){ len=fread(buf,1,SZ,stdin); p=0; if(len==0) return EOF; }
        return (unsigned char)buf[p++];
    }
    bool nextLine(char *out, int &outlen){
        int c;
        for(;;){ c=getch(); if(c==EOF) return false; if(c!='\n'&&c!='\r') break; }
        int k=0;
        while(c!=EOF && c!='\n' && c!='\r'){ if(k<60) out[k++]=(char)c; c=getch(); }
        out[k]=0; outlen=k;
        return true;
    }
};
U readGraphBasic(const char* line, int len){
    check(len==1+(n*(n-1)/2+5)/6 && line[0]==63+n);
    U code=0;
    fill(adj,adj+n,0);
    for(int i=0,k=0;i<n;i++)for(int j=0;j<i;j++,k++){
        if(!(((line[1+k/6]-63)>>(5-k%6))&1))continue;
        code|=U(1)<<k;
        adj[i]|=bit(j);adj[j]|=bit(i);
    }
    triangles.clear();
    return code;
}
bool triangleFree(int m){
    for(auto [a,b,c]:triangles)if((m>>a&1)&&(m>>b&1)&&(m>>c&1))return false;
    return true;
}
// Search heuristically for an orientation. allowed = -1 forbids all conflicts.
bool extend(int t,int allowed){
    if(--budget<=0)return false;
    while(t<(int)triangles.size()){
        auto [a,b,c]=triangles[t];
        if(!(chosen[a]&(bit(b)|bit(c)))&&!(chosen[b]&bit(c)))break;
        ++t;
    }
    if(t==(int)triangles.size())return true;
    auto [a,b,c]=triangles[t];
    for(int x:{a,b,c})if(head[x]<0)for(int y:{a,b,c}){
        if(x==y||(chosen[x]&chosen[y]))continue;
        bool ok=true;
        for(int w=0;w<n;w++){
            int z=head[w];
            if(z<0||w==y||z==y||z==x||!edge(x,w)||edge(x,z)||edge(y,w))continue;
            if((bit(x)|bit(y)|bit(w)|bit(z))!=allowed){ok=false;break;}
        }
        if(!ok)continue;
        head[x]=y; chosen[x]|=bit(y);chosen[y]|=bit(x);
        if(extend(t+1,allowed))return true;
        head[x]=-1;chosen[x]^=bit(y);chosen[y]^=bit(x);
    }
    return false;
}
// Reconstruct the red graph independently and check both colours directly.
void verify(int allowed){
    int red[NMAX]={};
    for(int i=0;i<n;i++)if(head[i]>=0){
        check(head[i]<n&&edge(i,head[i]));
        red[i]|=bit(head[i]);red[head[i]]|=bit(i);
    }
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(edge(i,j)){
        if(red[i]&bit(j))check(!(red[i]&red[j]));
        else{
            check(!(adj[i]&adj[j]&~(red[i]|red[j])));
            if(head[i]<0||head[j]<0)continue;
            int mask=bit(i)|bit(j)|bit(head[i])|bit(head[j]);
            if(triangleFree(mask))check(mask==allowed);
        }
    }
}
bool orient(int allowed,int limit){
    budget=limit;
    fill(head,head+n,-1);fill(chosen,chosen+n,0);
    if(!extend(0,allowed))return false;
    verify(allowed);
    return true;
}
bool tripartite(){
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++){
        int m=adj[i]&adj[j]&adj[k];
        if(sizeOf(m)<6)continue;
        for(int p=m;p;p&=p-1)for(int q=p&(p-1);q;q&=q-1)for(int r=q&(q-1);r;r&=r-1)
            if(sizeOf(m&adj[__builtin_ctz((unsigned)p)]&adj[__builtin_ctz((unsigned)q)]&adj[__builtin_ctz((unsigned)r)])>=3)
                return true;
    }
    return false;
}
// Forced four-sets and row-capacity overload.
bool overload(int limit,vector<int>& forced){
    forced.clear();
    vector<int> rows;
    for(int m=0;m<(1<<n);m++){
        if(sizeOf(m)<4||sizeOf(m)>6||!triangleFree(m))continue;
        rows.push_back(m);
        if(sizeOf(m)!=4)continue;
        bool possible=false;
        for(int i=0;i<n;i++)if(m&bit(i))for(int j=0;j<i;j++)if((m&bit(j))&&edge(i,j)){
            if((adj[i]&~adj[j]&m&~bit(j))&&(adj[j]&~adj[i]&m&~bit(i)))possible=true;
        }
        if(possible&&orient(m,limit))forced.push_back(m);
    }
    for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
        if(i!=j&&!edge(i,j))continue;
        int mask=bit(i)|bit(j);
        int cap=i==j?9-sizeOf(adj[i]):5-sizeOf(adj[i]&adj[j]);
        int required=0,best=0;
        for(int f:forced)if((f&mask)==mask)required++;
        if(!required)continue;
        for(int r:rows)if((r&mask)==mask){
            int count=0;
            for(int f:forced)if((f&mask)==mask&&!(f&~r))count++;
            best=max(best,count);
        }
        if(required>cap*best)return true;
    }
    return false;
}

// ---------------------------------------------------------------------------
// Necessary filter for an extremal degree-nine pivot residual on 12 vertices.
using Sig=uint64_t;
static unordered_set<Sig> good8sig, good9sig, good8seq, good9seq;
static unordered_map<Sig,int> good9maxEdges;
static uint64_t bloomSeq[65536];
static inline void bloomAdd(Sig x){
    uint64_t h=x*11400714819323198485ULL;
    bloomSeq[(h)&65535] |= 1ULL<<((h>>16)&63);
    bloomSeq[(h>>22)&65535] |= 1ULL<<((h>>38)&63);
}
static inline bool bloomMaybe(Sig x){
    uint64_t h=x*11400714819323198485ULL;
    if(!(bloomSeq[(h)&65535] & (1ULL<<((h>>16)&63)))) return false;
    if(!(bloomSeq[(h>>22)&65535] & (1ULL<<((h>>38)&63)))) return false;
    return true;
}

Sig seqKey(int mask, const int *A){
    int ds[10], m=0;
    for(int v=0;v<n;v++) if(mask>>v&1) ds[m++]=__builtin_popcount((unsigned)(A[v]&mask));
    sort(ds,ds+m);
    Sig key=(Sig)m<<36;
    for(int i=0;i<m;i++) key |= (Sig)ds[i] << (4*i);
    return key;
}
Sig seqKeyM(int mask, const int *A, int m){
    int ds[10], c=0;
    for(int v=0;v<m;v++) if(mask>>v&1) ds[c++]=__builtin_popcount((unsigned)(A[v]&mask));
    sort(ds,ds+c);
    Sig key=(Sig)c<<36;
    for(int i=0;i<c;i++) key |= (Sig)ds[i] << (4*i);
    return key;
}

Sig subHash(int mask, const int *A){
    int d[NMAX];
    for(int v=0;v<n;v++) d[v]=__builtin_popcount((unsigned)(A[v]&mask));
    Sig desc[NMAX]; int cnt=0;
    for(int v=0;v<n;v++) if(mask>>v&1){
        int vals[10], m=0, nb=A[v]&mask;
        for(int w=0;w<n;w++) if(nb>>w&1) vals[m++]=d[w];
        sort(vals,vals+m);
        Sig packed=0;
        for(int i=0;i<m;i++) packed |= (Sig)vals[i] << (4*i);
        desc[cnt++]=((Sig)d[v]<<36)|packed;
    }
    sort(desc,desc+cnt);
    Sig h=1469598103934665603ULL;
    for(int i=0;i<cnt;i++){ h^=desc[i]; h*=1099511628211ULL; }
    return h;
}
int parseSmall(const string &line, int *A){
    int m=line[0]-63;
    fill(A,A+NMAX,0);
    int idx=0;
    for(int q=1;q<(int)line.size()&&idx<m*(m-1)/2;q++){
        int v=line[q]-63;
        for(int b=5;b>=0&&idx<m*(m-1)/2;b--,idx++)
            if(v>>b&1){ /* placeholder unused */ }
    }
    // decode via code convention, then C(m,2) pair loop
    U code=0; idx=0;
    for(int q=1;q<(int)line.size()&&idx<m*(m-1)/2;q++){
        int v=line[q]-63;
        for(int b=5;b>=0&&idx<m*(m-1)/2;b--,idx++)
            if(v>>b&1) code |= U(1)<<idx;
    }
    idx=0;
    for(int i=0;i<m;i++)for(int j=0;j<i;j++,idx++)
        if(code>>idx&1){ A[i]|=1<<j; A[j]|=1<<i; }
    return m;
}
void addLinkTable(const string &fn, int target){
    ifstream in(fn);
    check(in.good());
    string line; int A[NMAX];
    while(getline(in,line)){
        if(line.empty()) continue;
        int m=parseSmall(line,A);
        check(m==target);
        bool good=true; int ed=0;
        for(int i=0;i<m;i++){int dg=sizeOf(A[i]); if(dg<2) good=false; ed+=dg;}
        if(!good||ed<20) continue; // minimum degree >= 2 and at least 10 edges
        bool near=false;
        for(int mask=0;mask<(1<<(m-1));mask++){
            int internal=0;
            for(int i=0;i<m&&internal<=1;i++)for(int j=i+1;j<m;j++)
                if((A[i]>>j&1)&&(((mask>>i)^(mask>>j))&1)==0) internal++;
            if(internal<=1){near=true;break;}
        }
        if(near) continue;
        for(int sub=0;sub<(1<<m);sub++){
            Sig h=subHash(sub,A);
            Sig sq=seqKeyM(sub,A,m);
            if(m==8){ good8sig.insert(h); good8seq.insert(sq); bloomAdd(sq); }
            else {
                good9sig.insert(h); good9seq.insert(sq); bloomAdd(sq);
                auto it=good9maxEdges.find(h);
                if(it==good9maxEdges.end()) good9maxEdges[h]=ed/2;
                else if(it->second<ed/2) it->second=ed/2;
            }
        }
    }
}

int main(int argc,char**argv){
  try {
    ios::sync_with_stdio(false);cin.tie(nullptr);
    check(argc>=2); n=stoi(argv[1]); check(n>=10&&n<=12);
    bool allMode = (argc>=3 && string(argv[2])=="all");
    bool passMode = (argc>=3 && string(argv[2])=="pass");
    bool deepMode = (argc>=3 && string(argv[2])=="deep");
    bool forceMode = (argc>=3 && string(argv[2])=="force");
    bool useFilter = (n==12 && !allMode && !deepMode && !forceMode);
    int LOW = (argc>=4 ? stoi(argv[3]) : 0);
    if(useFilter){
        addLinkTable("links8.g6",8);
        addLinkTable("links9.g6",9);
        check(!good8sig.empty()&&!good9sig.empty());
    }
    long long count=0, filtered=0, plain=0, part=0, over=0, other=0;
    vector<int> forced;
    static FastInput fin; char line[64]; int linelen;
    while(fin.nextLine(line,linelen)){
        U code=readGraphBasic(line,linelen);
        count++;
        if(deepMode){
            buildTriangles();
            if(orient(-1, 50000000)) cout<<"OK "<<code<<"\n";
            else cout<<"NO "<<code<<"\n";
            continue;
        }
        if(forceMode){
            buildTriangles();
            int lim = (argc>=4 ? stoi(argv[3]) : 100000);
            vector<int> forced;
            bool ov = overload(lim,forced);
            cout<<code<<" "<<(ov?1:0);
            for(int x:forced) cout<<" "<<x;
            cout<<"\n";
            continue;
        }
        if(useFilter){
            int deg[NMAX];
            int e=0;
            for(int i=0;i<n;i++){deg[i]=sizeOf(adj[i]);e+=deg[i];}
            e/=2; if(*max_element(deg,deg+n)>9){filtered++;continue;}
            // Cheap test first: sorted internal degree sequence. Only when it
            // passes do we compute the full neighbourhood invariant.
            int opt8=0,opt9=0,q8=0,q9=0; bool ok=true; int Mval[NMAX]={};
            for(int i=0;i<n;i++){
                int mask=adj[i];
                int ds[10],m=0;
                for(int v=0;v<n;v++) if(mask>>v&1) ds[m++]=sizeOf(adj[i]&adj[v]);
                for(int q=1;q<m;q++){ int val=ds[q], r=q-1; while(r>=0&&ds[r]>val){ds[r+1]=ds[r];r--;} ds[r+1]=val; }
                Sig sq=(Sig)m<<36;
                for(int q=0;q<m;q++) sq|=(Sig)ds[q]<<(4*q);
                bool maybe=bloomMaybe(sq);
                if(!maybe){ok=false;break;}
                bool cand8=(deg[i]<=8 && good8seq.count(sq));
                bool cand9=(deg[i]>=1 && deg[i]<=9 && good9seq.count(sq));
                if(!cand8&&!cand9){ok=false;break;}
                if(cand8) q8|=1<<i;
                if(cand9) q9|=1<<i;
            }
            if(ok){
                for(int i=0;i<n;i++){
                    if(!((q8|q9)>>i&1)){ok=false;break;}
                    Sig h=subHash(adj[i],adj);
                    if((q8>>i&1) && good8sig.count(h)) opt8|=1<<i;
                    if((q9>>i&1) && good9sig.count(h)){ opt9|=1<<i; Mval[i]=good9maxEdges[h]; }
                    if(!((opt8|opt9)>>i&1)){ok=false;break;}
                }
            }
            if(!ok){ filtered++; continue; }
            bool found=false;
            for(int b=8;b<=22 && !found && ok;b+=2)for(int s=0;s<=9 && !found;s++){
                if(s>b-1)continue;
                int h=b-1-s; if(h<0||h>12)continue;
                if(b*(9-s)>8*(22-b))continue;
                int t=e-16-b/2+s;
                if(t<10||t>16)continue;
                int must9=0,must8=0;
                for(int i=0;i<12;i++){
                    bool a8=(opt8>>i&1),a9=(opt9>>i&1);
                    if(!a8&&!a9){ok=false;break;}
                    if(a8&&!a9)must8|=1<<i;
                    if(a9&&!a8)must9|=1<<i;
                }
                if(!ok)break;
                if(sizeOf(must9)>h||sizeOf(must8)>12-h)continue;
                vector<int> optional;
                for(int i=0;i<12;i++) if(!(must8>>i&1)&&!(must9>>i&1)) optional.push_back(i);
                int need=h-sizeOf(must9);
                if(need<0||need>(int)optional.size())continue;
                int lim=1<<optional.size();
                for(int sub=0;sub<lim && !found;sub++){
                    if(sizeOf(sub)!=need)continue;
                    int H=must9;
                    for(int k=0;k<(int)optional.size();k++) if(sub>>k&1) H|=1<<optional[k];
                    bool bad=false;
                    for(int i=0;i<12&&!bad;i++)for(int j=i+1;j<12&&!bad;j++)if(edge(i,j)){
                        bool hi=(H>>i&1),hj=(H>>j&1);
                        int cap=(hi&&hj)?5:4;
                        if(sizeOf(adj[i]&adj[j])>cap)bad=true;
                    }
                    for(int i=0;i<12&&!bad;i++)if(H>>i&1){
                        if(sizeOf(adj[i]&H)>s)bad=true;
                        // universal lower bound for every degree-nine residual
                        if(16+b/2+Mval[i]-sizeOf(adj[i]&H)<LOW)bad=true;
                    }
                    if(!bad)found=true;
                }
            }
            if(!found){ filtered++; continue; }
            if(passMode){ fwrite(line,1,linelen,stdout); fputc('\n',stdout); continue; }
        }
        buildTriangles();
        if(orient(-1,1500)){plain++;continue;}
        if(tripartite()){part++;continue;}
        if(orient(-1,30000)){plain++;continue;}
        if(n>=11){
            if(overload(3000,forced)){over++;continue;}
            if((__builtin_popcountll(code)+__builtin_popcountll(code>>64))<=30){
                if(orient(-1,1000000)){plain++;continue;}
                if(overload(300000,forced)){over++;continue;}
            }
        }else{
            if(orient(-1,30000000)){plain++;continue;}
        }
        other++;
        cout<<code;
        for(int f:forced)cout<<" "<<f;
        cout<<"\n";
    }
    check(count>0);
    cerr<<count<<" "<<filtered<<" "<<plain<<" "<<part<<" "<<over<<" "<<other<<endl;
  } catch(const exception &e) {
    cerr<<"ERR "<<e.what()<<endl;
    return 2;
  }
}
