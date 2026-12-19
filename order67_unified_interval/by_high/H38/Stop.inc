// All margins are in units of 2*(a-part) times the supplied integer prices.
using Z38=long long;
struct Type38 { Z38 d,p,l,z,b,g; };
struct Price38 { int a,part; Z38 S,V,U,L,q; vector<Type38> rows; };
// TABLES38

int reach38(int a,int b,int t) {
    int cap[]={a,a,a,a,24+b,18+b-(b>=2),14+(b>=3)+max(0,b-4),
               12+max(0,b-3),9+(b>0)+max(0,b-4),7+b,4+b,3+b,1+b,0};
    return a-cap[t];
}

// Maximum combined loss at the r inactive and m mixed vertices.
// At t>1 allow each marked degree separately, relaxing the cut total.
Z38 extra38(int id,int m,int c) {
    static map<array<int,3>,Z38> saved;
    auto key=array<int,3>{id,m,c};
    auto found=saved.find(key);
    if(found!=saved.end()) return found->second;
    auto &v=prices38[id];
    int r=29-v.a, n=v.a-v.part, h=38-m;
    Z38 total=0;
    for(int mix=0;mix<=1;mix++) {
        int count=mix?m:r;
        if(!count)continue;
        Z38 worst=-1000000000000000LL;
        for(int j=5;j<=13;++j) {
            if(m+r==1 && j!=c)continue;
            for(int bare=0;bare+j<=13;++bare) {
                if((bare>=6)!=bool(mix) || bare+j<6)continue;
                int w=2*bare+j;
                Z38 delta=n*v.q*h*(18+3*mix-w);
                for(int t=0;t<=bare;++t) {
                    Z38 over=0;
                    for(auto [d,p,l,z,b,g]:v.rows)if(d>p)
                        over=max(over,2*(n*(b+z*(j+bare-t))-l*(n*w-(p==v.part)*(w-2*t))));
                    worst=max(worst,over*t-delta);
                }
            }
        }
        if(worst==-1000000000000000LL)return saved[key]=-1000000000000000LL;
        total+=count*worst;
    }
    return saved[key]=total;
}

using Form38=array<Z38,5>;
vector<Form38> forms38(int a,int part,int e,int c,int u,int m,int x,int bare) {
    vector<Form38> ans;
    int h=38-m,n=a-part;
    int W=1206-e-c-2*u+2*x+3*m;
    for(int id=0;id<int(prices38.size());id++) {
        auto &v=prices38[id];
        if(a!=v.a || part!=v.part)continue;
        Form38 R;
        R.fill(1000000000000000LL);
        for(auto [d,p,l,z,b,g]:v.rows) {
            int f=2*F12[66-d-(p<=part)-41]+9*(part && p==0);
            int avg=(p==part)*(18*a-e-c-2*u-36*part);
            Z38 A=max(a-p-p*(13-d+p),Z38(reach38(a,bare,d-p)));
            Z38 score=l*(n*(2*f-W)+2*avg)+2*n*(z*A+b*(d-p)+g*p
                     +v.q*h*max(0LL,9-d)-v.S*max(0LL,d-9));
            int column=max(0LL,d-9);
            R[column]=min(R[column],score);
        }
        Z38 delta=(a==29 && m==0)?((67+x-u)&1):0;
        Z38 common=2*n*(v.S*x-a*v.U-(e+c)*v.V-u*v.L+v.q*h*delta)-extra38(id,m,c);
        for(int i=1;i<5;i++)R[i]-=R[0];
        R[0]=h*R[0]+common;
        ans.push_back(R);
    }
    return ans;
}

bool stop38(int a,int E,int e,int c,int u,int m,int x,int bare,const int* cnt) {
    static map<array<int,8>,vector<Form38>> saved;
    int part=(a==29 && E>=34);
    array<int,8> key{a,part,e,c,u,m,x,bare};
    auto [it,fresh]=saved.try_emplace(key);
    if(fresh){
        it->second=forms38(a,part,e,c,u,m,x,bare);
        for(int v:key)point<<v<<" ";
        for(auto &f:it->second)for(auto value:f)point<<value<<" ";
        point<<"\n";
    }
    for(auto &f:it->second){
        Z38 y=f[0];
        for(int i=0;i<4;i++)y+=cnt[i]*f[i+1];
        if(y>0)return false;
    }
    return true;
}
