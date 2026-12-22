// Exact projected degree and incidence search. See JointProof.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
using I=long long;
using Wide=__int128_t;
using Cut=array<I,16>;
using Price=array<Wide,10>;
constexpr I scale=1000000000000000000LL;
vector<Price> extraPrices[35][53];
bool advanced=false;
Wide readPrice(istream &in){
    string s;
    in>>s;
    assert(in && !s.empty() && s.size()<=31);
    int sign=s[0]=='-'?-1:1;
    Wide x=0;
    for(size_t i=sign<0;i<s.size();i++){
        assert(s[i]>='0' && s[i]<='9');
        x=10*x+s[i]-'0';
    }
    return x*sign;
}
vector<Cut> cuts[35][53];
int donor[35][4][14];
int cap[44][35][8];
vector<array<int,4>> cover[35];
struct Family {int n,x,d,b,m;};
vector<vector<Family>> families;
struct Mix {int f,g,h,z,w,q,ai,ii,hi,hh,tmin;
    int penalty() const {return f?50:(g?52:58);}
    int cost() const {return f+2*g+3*h;}};
using Key=array<int,3>;
map<Key,vector<Mix>> mixed;
map<Key,int> signed33;
map<array<int,5>,array<int,2>> closure;
map<Key,array<int,4>> rates;
int ceilpos(int x,int d){return x>0?(x+d-1)/d:0;}
int first(I mask){assert(mask>0);return __builtin_ctzll(mask);}
const vector<Mix>& options(int r,int c,int m){
    Key key={r,c,m};
    auto it=mixed.find(key);
    if(it!=mixed.end())return it->second;
    auto &all=mixed[key];
    int n=r+m;
    if((c==0)!=(n==0) || (c>0 && c<5) || (c>0 && c<=8 && n!=1))return all;
    if((c==9 || (advanced && c<=11))&&n>2)return all;
    for(int z=-3*r;z<=5*r;z++){
        int S=8*r+z;
        vector<Mix> front;
        for(int f=0;f<=m;f++)for(int g=0;g<=m-f;g++){
            int h=m-f-g,T=5*f+6*g+7*h;
            if(c==9 && n==2 && (S+T!=11 || h>0 || g>1))continue;
            if(S+T<c || (S+T-c)%2 || 3*(S+T-c)>2*n*n)continue;
            // Peel all original degree-five mixed highs. At most c of
            // their spokes go to A, the other ends must retain five.
            if(5*f>c+S-5*r+g+2*h)continue;
            // Apply the adaptive rank cut both before and after peeling
            // the mixed fives. At least lost edges must terminate in I.
            int lost=max(0,5*f-c-g-2*h);
            int small=8*(5*f+4*g+h)-10*c;
            if(small>min({10*S,14*S-44*r,28*S-184*r+4*((13*r-S)/8)}))continue;
            if(small>min({10*S-2*lost,14*S-44*r-6*lost,
                          28*S-184*r+4*((13*r-S+lost)/8)-20*lost}))continue;
            // Also use S = mixed highs plus every inactive with h<=7.
            if(advanced && 5*f+4*g+3*h+10*ceilpos(-z,3)>c+S)continue;
            int w=3*f+2*g+h+z, q=76*f+52*g+26*h+29*z;
            int tmin=ceilpos(small-24*r-21*z+13*lost,23);
            if(tmin>5*r)continue;
            if(any_of(front.begin(),front.end(),[&](Mix a){return a.w>=w && a.q>=q && a.q+2*a.f>=q+2*f && a.tmin<=tmin && a.cost()<=f+2*g+3*h && a.penalty()<=(f?50:(g?52:58));}))continue;
            int maxai=min(c,S);
            bool ok=false;
            for(int ai=max(0,c-T);ai<=maxai&&!ok;ai++){
                int outside=c-ai;
                int lower=max({outside,S+c-2*ai-2*(r*r/3),T-2*(m*m/3),
                   ceilpos(4*(5*f+4*g+h),5)});
                int hi=min({T,S+c-2*ai,outside+r*m});
                hi-=(T-hi)%2;
                if(hi<lower)continue;
                if(advanced && m){
                    int cost=5*f+4*g+3*h;
                    if(hi<max({cost,3*m+2,m<=4?array<int,5>{0,5,9,12,15}[m]:0}))continue;
                    if(hi==cost && !f && g<3)continue;
                }
                int five=max(0,hi-7*h-6*g),six=max(0,hi-7*h-five);
                if(32*(5*f+4*g+h)+8*five+5*six>40*hi)continue;
                int ii=(S+c-2*ai-hi)/2,hh=(T-hi)/2;
                assert(ii>=0 && hh>=0 && 3*ii<=r*r && 3*hh<=m*m);
                front.erase(remove_if(front.begin(),front.end(),[&](Mix a){return a.w<=w && a.q<=q && a.q+2*a.f<=q+2*f && a.tmin>=tmin && a.cost()>=f+2*g+3*h && a.penalty()>=(f?50:(g?52:58));}),front.end());
                front.push_back({f,g,h,z,w,q,ai,ii,hi-outside,hh,tmin});
                ok=true;
            }
        }
        all.insert(all.end(),front.begin(),front.end());
    }
    sort(all.begin(),all.end(),[](Mix x,Mix y){return x.q-58*max(0,x.z)>y.q-58*max(0,y.z);});
    return all;
}
struct Row{
    int H,a,E,D,e,j,W,Q,x,X,p,P,B,C,N;
    I nm,tm,um;
    int k0,k1,prior,box,L,hit,Y,mmax,cmax,amax,imax;
};
struct Line{Wide v; I c,u,t,x,C,N;};
struct Answer{
    int x,P,B,C,N,m,u,t,aa,rich;
    Mix v;
};
using Pop=array<int,6>;
map<Key,Pop> core;
Pop degrees(int H,int a,int E){
    Key key={H,a,E};
    if(core.count(key))return core[key];
    auto lim=cap[H][a];
    Pop ans={};int best=10000;
    for(int p=0;p<=(a==24?0:E/5);p++)for(int q=0;q<=(a==24?0:(E-5*p)/4);q++)
    for(int s=0;s<=(a==24?0:(E-5*p-4*q)/3);s++)
    for(int t=0;t<=min(lim[4],(E-5*p-4*q-3*s)/2);t++){
        int n9=E-5*p-4*q-3*s-2*t,T=p+q+s+t,n8=a-T-n9;
        if(n8<lim[1]||n8>lim[2]||n9>lim[3]||T<lim[5]||T>lim[6]||10*(a-n8)+E<2*a)continue;
        if(a==24 && (t<1||t>(E==20?7:E==22?10:12)))continue;
        if(advanced && E==16 && ((a<=28 && !T) || p || (a>=30 && q) || (a==31 && T)))continue;
        int v=20*p+12*q+6*s+2*t;
        if(v<best){best=v;ans={n8,n9,t,s,q,p};}
    }
    return core[key]=ans;
}
struct Option {int m,t,w,q,reserve,cost; Mix v;};
map<array<I,5>,vector<Option>> memo;
const vector<Option>& choices(int r,int c,int maxm,I tm,int parity){
    array<I,5> key={r,c,maxm,tm,parity};
    auto it=memo.find(key);
    if(it!=memo.end())return it->second;
    auto &all=memo[key];
    for(int m=0;m<=maxm;m++)for(Mix v:options(r,c,m)){
        I mask=tm & ~((1LL<<max(v.tmin,v.z))-1);
        // For each parity the smallest t is best in every remaining test.
        for(I bits:{mask&0x5555555555555555LL,mask&0x2aaaaaaaaaaaaaaaLL}){
            if(!bits)continue;
            int t=first(bits);
            if(t-v.z>7*r)continue;
            int loss=1-((parity+t-v.z)&1);
            int reserve=m+int(loss&&!v.f&&!v.g);
            int w=v.w-2*t-2*loss,q=v.q-58*t-loss*v.penalty();
            int cost=v.cost()+loss+t;
            if(any_of(all.begin(),all.end(),[&](Option x){
                return (!advanced || x.m==m)&&x.w>=w&&x.q>=q&&x.q+2*x.v.f>=q+2*v.f&&x.t<=t&&x.reserve<=reserve&&x.cost<=cost;
            }))continue;
            all.push_back({m,t,w,q,reserve,cost,v});
        }
    }
    reverse(all.begin(),all.end());
    return all;
}
int ceiling(Wide n,I d){
    assert(d>0);
    if(n<=0)return 0;
    return int(min<Wide>(100000,(n+d-1)/d));
}
bool search(Row l, Answer &ans,int target=0,bool highest=false){
    int a=l.a,H=l.H,E=l.E,e=l.e,D=l.D,i=(e-E)/2,r=67-H-a;
    auto [b14,b10,b6,bw]=advanced?rates.at({a,E,D}):array<int,4>{};
    l.W=max(bw,l.W);
    l.Q=max(b14,l.Q);
    if(l.j>l.hit || i>l.imax || degrees(H,a,E)==Pop{})return false;
    int hi=target?target:l.X;
    int lo=target?target:l.x;
    if(H==43)lo=max(lo,(134+E)/2);
    if(hi<lo || hi<l.x || lo>l.X)return false;
    vector<Line> planes;
    for(auto &v:cuts[a][E]){
        assert(!v[7]&&!v[12]&&!v[13]&&v[14]>=0&&v[15]<=0&&v[10]>=0);
        Wide base=v[0]+Wide(v[1])*H+Wide(v[2])*D+Wide(v[3])*e+
             Wide(v[4])*l.L+Wide(v[5])*l.W+Wide(v[6])*l.Q;
        planes.push_back({base,v[8],v[9],v[10],v[11],v[14],v[15]});
    }
    bool found=false;
    for(I um=l.um;um;um&=um-1){
        int u=first(um),c=D-e-u;
        if(c<0 || c>l.cmax || (c==0&&r) || (c>0&&c<5) || (r>=2&&c<9))continue;
        if(H==33 && c>=9){
            assert(e<=22 && D-e>=9 && D-e<=14);
            if(c>signed33.at({a,e,D}))continue;
        }
        int aa=ceilpos(5*a-e-u-l.k1,2),K=5*a-e-u-2*aa;
        if(K<l.k0 || aa>l.amax || 2*aa>5*a-D || (a==24&&e+2*aa>24))continue;
        int aahi=min({l.amax,(5*a-D)/2,(5*a-e-u-l.k0)/2});
        if(a==24)aahi=min(aahi,(24-e)/2);
        bool fail=false;
        for(auto [t,s,g,M]:cover[a]){
            if(t*(e+2*aa)+s*u+g*c>M){fail=true;break;}
            aahi=min(aahi,(M-s*u-g*c-t*e)/(2*t));
        }
        if(advanced && a==25)aahi=min(aahi,(17807-607*e-397*u)/1014);
        if(advanced && a==25 && 607*e+397*u>17807)continue;
        if(fail || aa>aahi)continue;
        int need=11*E+max(E+24*i,6+6*c+20*i)-6*a;
        int F=lo,G=hi,t0=first(l.tm);
        vector<Line> extra;
        for(auto v:planes){
            v.v+=Wide(c)*v.c+Wide(u)*v.u;
            Wide B=v.v+Wide(v.t)*t0+Wide(v.N)*l.N+Wide(v.C)*l.C;
            if(v.x<0)F=max(F,ceiling(B,-v.x));
            else if(v.x>0){
                if(B>0){fail=true;break;}
                G=min(G,(int)min<Wide>(100000,-B/v.x));
            }else if(B>0){fail=true;break;}
            if(v.N||v.C||v.t)extra.push_back(v);
        }
        if(fail||F>G)continue;
        // Total slack is odd. The large pure vertices contribute 4P-X.
        for(int parity=0;parity<2;parity++){
        if(target && target%2!=parity)continue;
        auto &mix=choices(r,c,l.mmax,l.tm,(u+parity)%2);
        int charge[44];
        vector<pair<Wide,Wide>> due[44];
        fill(begin(charge),end(charge),-1);
        for(auto &mix0:mix){
            int m=mix0.m,t=mix0.t;
            if(charge[m]<0){
                Wide bound=0;
                for(auto [k,h,d,w,b,f,g,da,di,dm]:extraPrices[a][E]){
                    Wide price=k+h*H+d*D-w*l.L+b*c-f*m+da*a+di*r+dm*m;
                    bound=max(bound,price+g*cap[H][a][0]);
                    if(g && price+g*5*a>Wide(F)*scale)due[m].emplace_back(price,g);
                }
                charge[m]=ceiling(bound,scale);
            }
            if(charge[m]>G)continue;
            int pmax=min(l.P,H-mix0.reserve);
            int baseQ=522*67-29*(D+u)+mix0.q;
            int qw=l.Q-baseQ;
            int ten=b10-baseQ,six=b6-baseQ-2*mix0.v.f;
            int ww=l.W-18*67+D+u-mix0.w;
            int lower=max({F,charge[m],ceilpos(ten-4*pmax,48),ceilpos(ww,2),ceilpos(qw-12*pmax,44),ceilpos(qw-4*pmax,48)});
            if(lower>G || pmax<l.p)continue;
            for(auto family:families[l.box]){
                int n=family.n;
                if(n>l.N || !(l.nm>>n&1))continue;
                int c0=max({n,l.C,l.B-family.m}), b0=max(l.B,c0);
                int b1=min({pmax,family.b,n+family.d+family.m});
                int c1=min(n+family.d,b1);
                if(c0>c1||b0>b1)continue;
                int low=max({lower,ceilpos(six,52),max(l.p,b0)+max(l.Y,b0+c0+n),ceilpos(qw-8*pmax-4*b1,44)});
                int top=min({G,family.x,pmax+b1+c1+n});
                if(low>top)continue;
                vector<Line> last;
                for(auto v:extra){
                    Wide b=v.v+Wide(v.N)*n+Wide(v.t)*t;
                    v.v=b;
                    b+=Wide(v.C)*c0;
                    if(v.x<0)low=max(low,ceiling(b,-v.x));
                    else if(b+Wide(v.x)*top>0){
                        if(v.x==0 || b>0){top=-1;break;}
                        top=int(-b/v.x);
                    }
                    if(v.C)last.push_back(v);
                }
                if(low>top)continue;
                for(int x=highest?top:low;x<=top && x>=low;x+=highest?-1:1){
                    if(highest && found && x<=ans.x)break;
                    if(x%2!=parity)continue;
                    int maxp=min({pmax,x-l.Y,x-n-b0-c0});
                    int minp=max({l.p,b0,ceilpos(ten-48*x,4),x-n-b1-c1,ceilpos(qw-44*x-4*b1,8)});
                    for(int P=maxp;P>=minp;P--){
                        int S=x-P-n;
                        int minc=max({c0,S-b1,S-P,ceilpos(S-family.m,2)});
                        int maxc=min({c1,S/2,S-b0,S-ceilpos(qw-44*x-8*P,4)});
                        for(int C=minc;C<=maxc;C++){
                            int B=S-C;
                            bool ok=true;
                            for(auto v:last)if(v.v+Wide(v.C)*C+Wide(v.x)*x>0){ok=false;break;}
                            if(!ok)continue;
                            int cnt[4]={P-B,B-C,C-n,n};
                            int rest=5*r+9*(H-P)-mix0.cost;
                            if(advanced && H==42 && e==28){
                                if(D!=28 || u || m)continue;
                                int light=42-P,n10=P-B,need0=18-3*n10;
                                int loss=1-parity;
                                int tau=max({loss,6-n10-2*light,ceilpos(need0-5*light,4),ceilpos(need0-6*light,3)});
                                tau+=(loss+tau)%2;
                                if(tau>min(3*light,14*light-need0))continue;
                                rest-=tau-loss;
                                if(2*x<ww+2*(tau-loss) || 44*x+8*P+4*B<qw+58*(tau-loss))continue;
                                if(48*x+4*P<ten+58*(tau-loss) || 52*x<six+58*(tau-loss))continue;
                            }
                            int rich=max(cap[H][a][0],5*a-D-2*aahi-rest);
                            int end=min(5*a-D-2*aa,7*P-B-C-n);
                            for(int j=0;j<14 && rich<=end;j++){
                                int price=2*j-18,demand=need;
                                for(int b=0;b<4;b++)demand-=cnt[b]*donor[a][b][j];
                                if(price>0)rich=max(rich,ceilpos(demand,price));
                                else if(demand>0)end=-1;
                                else if(price<0)end=min(end,(-demand)/(-price));
                            }
                            if(rich>end)continue;
                            // Each fixed internal count gives an interval
                            // in rich. Additional price costs increase in rich.
                            int actual=-1,priced=rich;
                            for(int b=aa;b<=aahi;b++){
                                if(advanced && H==42){
                                    auto entry=closure.find({E,e,D,b,u});
                                    if(entry==closure.end())continue;
                                    auto [allowed,threshold]=entry->second;
                                    if(!(I(allowed)>>m&1) || x<threshold)continue;
                                }
                                int floor=max(priced,5*a-D-2*b-rest);
                                if(advanced){
                                    auto force=[&](int n,int t,int demand){
                                        if(P>=n)floor=max(floor,demand+(P-n)*ceilpos(demand,t));
                                    };
                                    force(14,5,a-18-b+int(b>=2));
                                    force(18,6,a-14-max(0,b-1));
                                    force(23,7,a-12-max(0,b-1));
                                    force(28,8,a-9-b);
                                }
                                if(floor<=min(end,5*a-D-2*b) && (actual<0 || floor<rich)){
                                    actual=b;
                                    rich=floor;
                                }
                            }
                            if(actual<0)continue;
                            for(auto [base,slope]:due[m])
                                if(base+slope*rich>Wide(x)*scale){ok=false;break;}
                            if(!ok)continue;
                            ans={x,P,B,C,n,m,u,t,actual,rich,mix0.v};
                            found=true;
                            if(highest){
                                if(x==hi)return true;
                                F=x+1;
                            }else{
                                if(x==lo)return true;
                                hi=G=top=x-1;
                            }
                            break;
                        }
                        if(G<x || (highest && found && ans.x==x))break;
                    }
                }
            }
        }
    }
    }
    return found;
}
int main(int argc,char**argv){
    assert(argc==5 || argc==9);
    struct Origin{int id,e,D,x; I tm,um;};
    vector<Origin> origins[35][53];
    ofstream routes;
    if(argc==9){
        ifstream file(argv[6]);routes.open(argv[7]);assert(file && routes);
        int a,E;Origin o;
        while(file>>o.id>>a>>o.e>>o.D>>E>>o.x>>o.tm>>o.um)origins[a][E].push_back(o);
        routes<<"id,H,a,E,D,e,j,X,u,t,c0\n";
    }
    advanced=(argc>=6);
    if(advanced){
        ifstream ratefile(argv[8]);
        int t,e,d;
        array<int,4> row;
        while(ratefile>>t>>e>>d>>row[0]>>row[1]>>row[2]>>row[3])rates[{t,e,d}]=row;
        ifstream data(argv[5]);
        assert(data);
        int a,E;
        while(data>>a>>E){
            Price p;
            for(auto &x:p)x=readPrice(data);
            assert(a>=25 && a<=34 && E>=16 && E<=52);
            extraPrices[a][E].push_back(p);
        }
    }
    ifstream rules(argv[1]),cert(argv[2]),input(argv[3]);
    ofstream out(argv[4]);
    assert(out && rules && cert && input);
    char type;
    while(rules>>type){
        int a,b,j;
        if(type=='l'){
            int e,B,u,x,y;
            rules>>a>>e>>b>>B>>u>>x>>y;
            closure[{a,e,b,B,u}]={x,y};
        }
        else if(type=='s'){int u;rules>>a>>b>>j>>u;signed33[{a,b,j}]=u;}
        else if(type=='d'){rules>>a>>b>>j;rules>>donor[a][b-10][(j+18)/2];}
        else if(type=='c'){array<int,4> x;rules>>a;for(auto &z:x)rules>>z;cover[a].push_back(x);}
        else {assert(type=='r');rules>>b>>a;for(auto &z:cap[b][a])rules>>z;}
        assert(rules);
    }
    int a,E,count=0;
    while(cert>>a>>E){
        Cut v;
        for(I &z:v)cert>>z;
        assert(cert && a>=24&&a<=34&&E<=52);
        cuts[a][E].push_back(v);count++;
    }
    cerr<<count<<" specialised integer prices\n";
    out<<"H,a,E,D,e,j,X,P,B,C,N,m,u,t,aa,rich,m5,m6,m7,sI,cAI,mII,mIH,mHH,n8,n9,n10,n11,n12,n13,near,hit,prior,Xmax\n";
    int total=0,live=0,last=0;
    Row l;
    while(input>>l.H){
        if(!l.H){
            int id,n;input>>id>>n;
            assert(id==(int)families.size());
            families.emplace_back(n);
            for(auto &v:families.back())input>>v.n>>v.x>>v.d>>v.b>>v.m;
            assert(input);
            continue;
        }
        input>>l.a>>l.E>>l.D>>l.e>>l.j>>l.W>>l.Q>>l.x>>l.X>>l.p>>l.P>>l.B>>l.C>>l.N
             >>l.nm>>l.tm>>l.um>>l.k0>>l.k1>>l.prior>>l.box>>l.L>>l.hit>>l.Y
             >>l.mmax>>l.cmax>>l.amax>>l.imax;
        assert(input && l.H>=33 && l.H<=43 && l.a>=24 && l.a<=34 && l.E<=52);
        if(l.H!=last){last=l.H;cerr<<"H="<<last<<" after "<<total<<" rows, "<<live<<" retained\n";}
        total++;
        Answer v{};
        if(!search(l,v))continue;
        live++;
        if(argc==9 && l.prior){
            for(auto o:origins[l.a][l.E]){
                if(o.D<l.D || o.e<l.e)continue;
                Row z=l;
                z.x=max(z.x,o.x);
                z.tm&=(1LL<<(64-__builtin_clzll(o.tm)))-1;
                if(!z.tm)continue;
                auto allowed=[&](int u){
                    int c=z.D-z.e-u;
                    for(I bits=o.um;bits;bits&=bits-1){
                        int c0=o.D-o.e-first(bits);
                        if(c0>=c && 2*(o.D-z.D)>=o.e-z.e+c0-c)return c0;
                    }
                    return -1;
                };
                for(I bits=z.um;bits;bits&=bits-1)
                    if(allowed(first(bits))<0)z.um^=bits&-bits;
                Answer y{};
                if(!z.um || !search(z,y))continue;
                for(int k:{o.id,z.H,z.a,z.E,z.D,z.e,z.j,y.x,y.u,y.t})routes<<k<<',';
                routes<<allowed(y.u)<<'\n';
            }
        }
        int near=0;
        for(int x=67;x<=(advanced?80:70);x++){
            Answer alt{};
            if(x>=v.x && search(l,alt,x))near|=1<<(x-67);
        }
        auto b=v.v;
        for(int value:{l.H,l.a,l.E,l.D,l.e,l.j,v.x,v.P,v.B,v.C,v.N,v.m,v.u,v.t,v.aa,v.rich,
                       b.f,b.g,b.h,v.t-b.z,b.ai,b.ii,b.hi,b.hh})out<<value<<',';
        for(auto n:degrees(l.H,l.a,l.E))out<<n<<',';
        Answer upper{};
        bool possible=search(l,upper,0,true);
        assert(possible && upper.x>=v.x);
        out<<near<<','<<l.hit<<','<<l.prior<<','<<upper.x<<'\n';
    }
    cerr<<total<<" records, "<<live<<" retained\n";
    assert(total==(advanced?119655:147876) && out);
}
