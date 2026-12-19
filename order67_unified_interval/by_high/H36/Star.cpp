// Integer verifier for the order 28 and 29 star certificate.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <string>
using namespace std;
using Z = long long;
using Vec = array<int,12>;
#if ORDER == 28
constexpr int M=124, caps[5]={17,17,17,16,8}, lights[5]={4,6,7,7,8};
constexpr Z constant=850502483, triangle=31292758;
constexpr Z edge[5][5]={
    {0,-62665389,-194915578,-337340862,-411400274},
    {0,0,-114674710,-264649706,-244830843},
    {0,0,0,-47164864,-57074296},
    {0,0,0,0,-28537148},
    {0,0,0,0,0}
};
constexpr Z mixed[5]={0,0,21796581,41202189,31292758};
constexpr Z extra[4]={-12420214,968891,-15253092,-2137464};
#elif ORDER == 29
constexpr int M=127,caps[5]={19,19,18,18,10},lights[5]={8,9,10,11,12};
constexpr Z constant=818615747,triangle=8353222;
constexpr Z edge[5][5]={
    {0,-106205251,-143198091,-278042959,-257159905},
    {0,0,-143198091,-278042959,-296778043},
    {0,0,0,-144391408,-286276850},
    {0,0,0,0,-317541766},
    {0,0,0,0,0}
};
constexpr Z mixed[5]={0,0,8353222,33412888,8353222};
constexpr Z extra[4]={-51610979,-154116945,-34606205,17303103};
#else
#error "Select -DORDER=28 or -DORDER=29"
#endif
Z best[5]={}, countRows[5]={};
int pc(int s){return __builtin_popcount(s);}
int first(int s){assert(s);return __builtin_ctz(s);}
int d,full,edges[4096],cached[4096],epoch;
Vec g,w;
void init(){
    full=(1<<d)-1;
    ++epoch;
    for(int s=1;s<=full;++s)
        edges[s]=edges[s&(s-1)]+pc(g[first(s)]&s);
}
bool strong(int s){
    if(pc(s)<8)return false;
    if(abs(cached[s])!=epoch){
        cached[s]=epoch;
        for(int a=s;a;a=(a-1)&s)if(edges[a]+edges[s^a]<2){
            cached[s]=-epoch;
            break;
        }
    }
    return cached[s]>0;
}
Z price(int a,int b){
    return a<b?edge[a][b]:-edge[b][a];
}
void check(Z score){
    int a=d-8;
    if(!countRows[a] || best[a]<score)best[a]=score;
    ++countRows[a];
    assert(score<0);
}
// Before removal of the centre a degree-nine centre that survives has
// exactly eight remaining positions. All are unprescribed in this link.
bool start(int v){
    int left=full^(1<<v);
    if(!strong(left))return true;
    int newLight=0;
    for(int s=left;s;s&=s-1){
        int i=first(s);
        int rem=w[i]-((g[i]>>v)&1);
        if(rem<0)return true;
        if(!rem)newLight|=1<<i;
    }
    for(int s=newLight;s;s&=s-1){
        int i=first(s);
        if(pc(g[i]&left)>3 || pc(g[i]&newLight)>1)return true;
    }
    return false;
}
bool permitted(){
    int closed=0;
    for(int v=0;v<d;v++)if(start(v)){
        int z=1<<v,last;
        do{
            last=z;
            for(int s=full^z;s;s&=s-1)
                if(pc(g[first(s)]&z)>=w[first(s)])z|=s&-s;
        }while(z!=last);
        int r=M-d+edges[z];
        for(int s=z;s;s&=s-1)r-=7+w[first(s)];
        if(r<65 || ORDER-1-pc(z)-(7+w[v]-pc(g[v]&z))<11)return false;
        if(z==full){
            ++closed;
            if(ORDER==29 && r==65 && 4*(28-d)-2*(7+w[v]-pc(g[v]))>65)return false;
        }
    }
    int r=M-8*d+edges[full];
    for(int i=0;i<d;i++)r-=w[i];
    if(d==8 && closed==8 && r<=68)return false;
    if(closed>=d-1 && r==65)return false;
    return true;
}
void small(int pos,int heavy,int must,int sum){
    if(sum>caps[d-8])return;
    if(pos<d){
        int lo=(heavy>>pos&1)+(must>>pos&1);
        for(int b=lo;b<=((heavy>>pos&1)?4:0);b++){
            w[pos]=b;
            small(pos+1,heavy,must,sum+b);
        }
        return;
    }
    int a=d-8;
    Z score=constant-1000000000LL*a+triangle*(2*edges[full]-3*d);
    for(int i=0;i<d;i++){
        int b=w[i],p=pc(g[i]);
        score+=price(a,b)+mixed[b]*p;
        if(b==1-a){
            int e=0,n=0;
            for(int s=g[i];s;s&=s-1){
                e+=w[first(s)]==0;
                n+=w[first(s)]==1;
            }
            score+=(1-2*a)*(extra[0]*(p==3)+extra[1]*(p==4)
                             +extra[2]*e+extra[3]*n);
        }
    }
    // All negative scores are already certified.
    if(score<0 || permitted())check(score);
}
// A heavy start must also be missing for all other starts when L>=8.
void manyLights(int heavy){
    int light=full^heavy,starts=0;
    for(int v=0;v<d;v++){
        int z=1<<v,last;
        do{
            last=z;
            for(int s=light&~z;s;s&=s-1)if(g[first(s)]&z)z|=s&-s;
        }while(z!=last && pc(z)<=d-8);
        if(!strong(full^z))starts|=1<<v;
    }
    assert(starts);
    int z=light|starts;
    assert(M-d-7*pc(z)-pc(z&heavy)+edges[z]<65);
}
set<Vec> sequences[5];
void large(int pos,int sum,Z score){
    if(sum>caps[d-8])return;
    if(pos<d){
        for(int b=pos?w[pos-1]:0;b<=4;b++){
            if(!b && pos>=lights[d-8])continue;
            w[pos]=b;
            large(pos+1,sum+b+(ORDER==28 && d==11?max(0,b-2):0),score+price(d-8,b));
        }
        return;
    }
    for(const Vec &seq:sequences[d-8]){
        int j=0,t=0,low=0;
        for(;j<d && seq[j]<=4+w[j];j++){
            t+=seq[j];
            if(w[j]<=1)low+=seq[j];
        }
        if(j==d)check(score+triangle*(t-3*d)-mixed[d-8]*low);
    }
}
int main(int argc,char **argv){
    assert(argc==3);
    ifstream seeds(argv[1]),links(argv[2]);
    assert(seeds && links);
    int ns=0,nSeq=0;
    string line;
    while(getline(seeds,line)){
        istringstream row(line);
        row>>d;
        assert(d==8||d==9);
        for(int i=0;i<d;i++)row>>g[i];
        int h,dummy,f;
        row>>h>>dummy>>f;
        assert(row && !(f&~h));
        init();
        ++ns;
        if(ORDER==29){
            // Every failed path omits at most one light neighbour.
            int k,path;
            row>>k;
            bool ok=true;
            while(k--){
                row>>path;
                assert(row && pc(path)==3);
                int missing=full&~(h|path);
                if(pc(missing)>1)ok=false;
                if(pc(missing)==1)
                    f|=g[first(missing)]&h&~path;
            }
            if(!ok)continue;
        }
        small(0,h,f,0);
    }
    assert(ns==6591);
    while(getline(links,line)){
        istringstream row(line);
        int v;
        d=0;
        while(row>>v){assert(d<12);g[d++]=v;}
        if(d<10)continue;
        ++nSeq;
        Vec seq{};
        int forced=0;
        for(int i=0;i<d;i++){
            seq[i]=pc(g[i]);
            if(seq[i]>4)forced|=1<<i;
        }
        sort(seq.begin(),seq.begin()+d);
        sequences[d-8].insert(seq);
        int lim=d-1-lights[d-8];
        if(pc(forced)>lim)continue;
        init();
        for(int h=forced;h<=full;h=(h+1)|forced)if(pc(h)<=lim)manyLights(h);
    }
    assert(nSeq==882+14002+278316);
    for(d=10;d<=12;d++)large(0,0,constant-1000000000LL*(d-8));
    for(int i=0;i<5;i++){
        assert(countRows[i]>0);
        cout<<8+i<<"  "<<countRows[i]<<"  "<<best[i]<<'\n';
    }
    Z target=ORDER*constant-(2*M-8*ORDER)*1000000000LL+6*triangle;
    assert(target==(ORDER==28?1826072:1789975995));
    cout<<"strict triangle target "<<target<<'\n';
}
