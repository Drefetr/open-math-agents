// Relaxed two-end cascade at order 25. See Cascade.md.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <fstream>
#include <map>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
int pc(int x) {return __builtin_popcount(x);}
int bit(int x,int i) {return (x>>i)&1;}
struct Seed {
    int n,g[9],m,s,must,weak;
    vector<int> locks;
};
vector<Seed> read(istream &in){
    vector<Seed> seeds;
    Seed a{};
    int k;
    map<vector<int>,int> cuts;
    while(in>>a.n){
        assert(a.n==8||a.n==9);
        for(int i=0;i<a.n;i++)in>>a.g[i];
        in>>a.m>>a.s>>a.must>>k;
        a.locks.resize(k);
        for(int &x:a.locks)in>>x;
        assert(in&&!(a.must&~a.m));
        vector<int> key(a.g,a.g+a.n);
        if(!cuts.count(key)){
            int mask=0;
            for(int b=0;b<(1<<(a.n-1));b++){
                int t=0,p[9];
                for(int j=0;j<a.n;j++){
                    p[j]=pc(a.g[j]&(bit(b,j)?b:~b));
                    t+=p[j];
                }
                for(int j=0;j<a.n;j++)if(t/2-p[j]<=1)mask|=1<<j;
            }
            cuts[key]=mask;
        }
        a.weak=cuts[key];
        seeds.push_back(a);
    }
    assert(in.eof()&&seeds.size()==6591);
    return seeds;
}
using Mask=bitset<112>;
struct Pop {int a,b,c;};
struct Arc {int key,rev,need,cap;};
struct Row {
    int n,h,k,s,p;
    vector<Arc> arcs;
    Mask support;
};
int peel(const Seed &a,int f,int area,int extra){
    int z=area&(~a.m|extra);
    for(;;){
        int old=z;
        for(int u=area&~(f|z);u;u&=u-1){
            int i=__builtin_ctz(u);
            if(a.g[i]&z)z|=1<<i;
        }
        if(z==old)return z;
    }
}
// Force an optional loss at a single nine for the opposite-link test.
bool limits(const Seed &a,int f,int E,int extra,int cap[]){
    int weight=E-(a.n-8)-pc(a.m)-pc(f);
    for(int path:a.locks){
        int lost=peel(a,f,((1<<a.n)-1)^path,extra),z=pc(lost);
        if(!z)continue;
        int cost=7*z+pc(a.m&lost);
        for(int u=lost;u;u&=u-1)cost-=pc(a.g[__builtin_ctz(u)]);
        int r=4-z;
        while(r>=0 && cost+max(0,r-2*(r*r/3))>weight+r*z)--r;
        if(r<0)return false;
        for(int u=lost;u;u&=u-1){
            int i=__builtin_ctz(u);
            cap[i]=min(cap[i],r);
        }
    }
    return true;
}
int code(int d,int p,int x,int y,int z,int weak,int back){
    return ((((((d-8)*2+(p-8))*6+x)*6+y)*6+z)*2+weak)*2+back;
}
void run(int M,const vector<Seed>& seeds,ostream& stats,ostream& columns){
    int E=2*M-200;
    vector<Pop> pops;
    for(int a=0;a<=25;a++)for(int b=0;b<=25-a;b++){
        int c=25-a-b;
        if(2*c+b<=E && E<=4*c+b)pops.push_back({a,b,c});
    }
    assert(pops.size()<=112);
    vector<Row> pool;
    long long total=0,coverage=0,paths=0,multiplicity=0;
    Mask allowed[2][10][10];
    for(int d=8;d<=9;d++)for(int h=0;h<=d;h++)for(int k=0;k<=h;k++){
        for(size_t j=0;j<pops.size();j++){
            auto [a,b,c]=pops[j];
            if(a>=d-h+(d==8)&&b>=h-k+(d==9)&&c>=k)
                allowed[d-8][h][k].set(j);
        }
    }
    for(auto &a:seeds){
        int n=a.n,h=pc(a.m),all=(1<<n)-1,optional=a.m^a.must;
        for(int b=optional;;b=(b-1)&optional){
            int f=b|a.must,k=pc(f),base[9];
            fill_n(base,n,9);
            ++total;
            if(h+k>22-n || h+k+(n-8)>E)++coverage;
            else if(!limits(a,f,E,0,base))++paths;
            else if(allowed[n-8][h][k].none())++multiplicity;
            else {
                Row row{n,h,k,a.s,0,{},allowed[n-8][h][k]};
                for(int i=0;i<n;i++){
                    int g=a.g[i],x=pc(g&~a.m),y=pc(g&a.m&~f),z=pc(g&f);
                    if(bit(f,i)){
                        if(n==8&&x==4)row.p++;
                        continue;
                    }
                    int p=8+bit(a.m,i),weak=bit(a.weak,i);
                    int need=pc(peel(a,f,all&~(g|(1<<i)),0));
                    // Store consecutive records for the two reverse cut bits.
                    for(int back=0;back<2;back++){
                        int cap=base[i];
                        if(back&&p==9){
                            int other[9];copy_n(base,n,other);
                            cap=limits(a,f,E,1<<i,other)?other[i]:-1;
                        }
                        row.arcs.push_back({code(n,p,x,y,z,weak,back),
                            code(p,n,x,y,z,back,weak),need,cap});
                    }
                }
                pool.push_back(move(row));
            }
            if(!b)break;
        }
    }
    stats<<M<<",local,"<<total<<','<<coverage<<','<<paths<<','<<multiplicity<<','<<pool.size()<<'\n';
    // Entry [i][j] stores populations admitting need <= i and cap >= j.
    using Offers=array<array<Mask,10>,10>;
    vector<Offers> table(2*2*6*6*6*2*2);
    for(int round=1;;round++){
        for(auto& t:table)t={};
        for(const auto& row:pool)for(auto a:row.arcs)if(a.cap>=0)
            table[a.key][a.need][a.cap]|=row.support;
        for(auto& t:table)for(int i=0;i<10;i++)for(int j=9;j>=0;j--){
            if(i)t[i][j]|=t[i-1][j];
            if(j<9)t[i][j]|=t[i][j+1];
        }
        long long before=0,after=0,none=0,failed=0;
        for(auto& row:pool){
            Mask next=row.support;
            before+=next.count();
            for(size_t i=0;i<row.arcs.size();i+=2){
                Mask both,any;
                for(int b=0;b<2;b++){
                    auto x=row.arcs[i+b];
                    auto &t=table[x.rev];
                    any|=t[9][0];
                    if(x.cap>=0)both|=t[x.cap][x.need];
                }
                none+=(next&~any).count();
                failed+=(next&any&~both).count();
                next&=both;
                if(next.none())break;
            }
            row.support=next;
            after+=next.count();
        }
        pool.erase(remove_if(pool.begin(),pool.end(),[](auto &r){return r.support.none();}),pool.end());
        assert(before==after+none+failed);
        stats<<M<<','<<round<<','<<before<<','<<none<<','<<failed<<",0,"<<after<<'\n';
        if(before==after)break;
    }
    map<array<int,6>,int> best;
    for(auto& row:pool)for(size_t j=0;j<pops.size();j++)if(row.support.test(j)){
        auto [a,b,c]=pops[j];
        array<int,6> key{a,b,row.n,row.h,row.k,row.p};
        auto [it,added]=best.emplace(key,row.s);
        if(!added)it->second=min(it->second,row.s);
    }
    for(auto &[key,s]:best){
        columns<<M;
        for(auto i:key)columns<<','<<i;
        columns<<','<<s<<'\n';
    }
}
int main(int argc,char** argv){
    assert(argc==4);
    ifstream in(argv[1]);
    ofstream stats(argv[2]),columns(argv[3]);
    auto seeds=read(in);
    stats<<"M,round,enter,coverage_or_missing,path_or_cap,multiplicity,remain\n";
    columns<<"M,d8,d9,d,h,k,p,slack\n";
    for(int M=108;M<=113;M++)run(M,seeds,stats,columns);
    assert(stats&&columns);
}
