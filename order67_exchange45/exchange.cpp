// Uses the orientation and row checks from order67_exclude45/scan.cpp.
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
bool overload(int limit,vector<int>& forced,int width=6){
    forced.clear();
    vector<int> rows;
    for(int m=0;m<(1<<n);m++){
        if(sizeOf(m)<4||sizeOf(m)>width||!triangleFree(m))continue;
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
        int cap=i==j?21-n-sizeOf(adj[i]):17-n-sizeOf(adj[i]&adj[j]);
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


// Test all replacements for x. An empty mask also tests deletion of x.
// In packing mode permit only rows using vertex 0 and no second member of X.
constexpr int X=(1<<3)|(1<<4)|(1<<6)|(1<<9)|(1<<10);
long long trials=0,loads=0;
bool exchange(const int* old,int x,bool packing,bool refine=false){
    int delta=n==12?9:10;
    int d=sizeOf(old[x]);

    for(int m=0;m<bit(n);m++){
        if(m&bit(x)||sizeOf(m)>delta-4)continue;
        if(!refine&&d>=delta-1&&m)break;
        if(packing&&(m&1)&&!(m&X))continue;
        int row=m|bit(x);
        bool tf=true;
        for(int p=row;p&&tf;p&=p-1){
            int i=__builtin_ctz(p);
            for(int q=old[i]&row;q;q&=q-1)
                if(old[__builtin_ctz(q)]&old[i]&row)tf=false;
        }
        if(!tf)continue;
        for(int i=0;i<n;i++)adj[i]=i==x?m:((old[i]&~bit(x))|((m&bit(i))?bit(x):0));
        buildTriangles();trials++;
        if(orient(-1,1500)||orient(-1,30000))continue;
        if(((packing&&d==6)||refine)&&m){
            vector<int> forced;
            if(overload(3000,forced,refine?8:7)||overload(300000,forced,refine?8:7)){loads++;continue;}
        }
        return false;
    }
    return true;
}
int main(int argc,char**argv){
    check(argc==2);
    string mode=argv[1];bool census=mode=="census";
    check(census||mode=="bounds"||mode=="nine"||mode=="ten");
    n=mode=="nine"?12:11;
    int delta=21-n;
    static FastInput fin; char line[64];int len;
    long long total=0,plain=0,swapCount=0,part=0,over=0,pack=0,left=0;
    while(fin.nextLine(line,len)){
        U code=readGraphBasic(line,len);total++;
        if(mode=="bounds"){
            int old[12];copy(adj,adj+n,old);
            cout<<code;
            for(int i=0;i<n;i++){
                int d=sizeOf(old[i]);
                int minimum=max(8,d+2);
                if(d>=5&&d<=7&&exchange(old,i,false,true))minimum=d+4;
                cout<<" "<<minimum;
            }
            cout<<"\n";
            continue;
        }
        buildTriangles();
        if(orient(-1,1500)||orient(-1,30000)){plain++;continue;}
        if(census){cout<<code<<"\n";left++;continue;}
        int old[12];copy(adj,adj+n,old);
        int best=0;for(int i=0;i<n;i++)best=max(best,sizeOf(old[i]));
        bool done=best>delta;
        for(int d=best;d>=delta-3&&!done;d--)
            for(int x=0;x<n&&!done;x++)if(sizeOf(old[x])==d)done=exchange(old,x,false);
        if(done){swapCount++;continue;}
        if(n==11){
            copy(old,old+n,adj);buildTriangles();
            vector<int> forced;
            if(overload(3000,forced,7)||overload(50000,forced,7)){over++;continue;}
        }
        if(n==12){
            copy(old,old+n,adj);buildTriangles();
            if(tripartite()){part++;continue;}
            vector<int> forced;
            if(overload(3000,forced)||overload(300000,forced)){over++;continue;}
            int good=0;
            for(int x=0;x<n;x++)if((X&bit(x))&&sizeOf(old[x])>=6)
                good+=exchange(old,x,true);
            if(good>9-sizeOf(old[0])){pack++;continue;}
        }
        cout<<code<<"\n";left++;
    }
    cerr<<total<<" "<<plain<<" "<<swapCount<<" "<<part<<" "<<over<<" "<<pack<<" "<<left<<" "<<trials<<" "<<loads<<endl;
    check(total>0);
    return mode=="nine"&&left?1:0;
}
