// Sample only. No census or orientation completeness claim.
#include <bits/stdc++.h>
#include "heads.hpp"
using namespace std;
using U=__uint128_t;
int pc(int z){return __builtin_popcount(z);}
int sid(int d,int *p){
    sort(p,p+d);
    int id=1;
    for(int i=0;i<d;i++)id=5*id+p[i];
    assert(id>=1 && id<3906250);
    return id;
}
int top[2][3906250];
int main(int argc,char**argv){
    assert(argc==2);
    ifstream tab(argv[1]);
    int n,t,d,p[9];
    while(tab>>n>>t>>d){
        assert(8<=n && n<=9 && 0<=d && d<=9);
        for(int i=0;i<d;i++)assert(tab>>p[i]);
        int &v=top[n-8][sid(d,p)];
        v=max(v,t);
    }
    assert(tab.eof() && top[0][1] && top[1][1]);
    long long count[6]={};
    string line;
    while(getline(cin,line)){
        assert(line.size()==14 && line[0]=='L');
        U code=0;
        int a[13]={};
        for(int i=1,k=0;i<13;i++)for(int j=0;j<i;j++,k++){
            if(((line[1+k/6]-63)>>(5-k%6))&1){
                code|=U(1)<<k;
                a[i]|=1<<j;a[j]|=1<<i;
            }
        }
        count[0]++;
        if(code>>64)count[1]++;
        int e=__builtin_popcountll((uint64_t)code)+__builtin_popcountll(uint64_t(code>>64));
        assert(e>=35 && e<=43);
        int must=0,can=0,link[13]={};
        bool ok=true;
        for(int i=0;i<13 && ok;i++){
            int d=0;
            for(int z=a[i];z;z&=z-1){
                int j=__builtin_ctz(z),c=pc(a[j]&a[i]);
                if(c>4){ok=false;break;}
                assert(d<9);
                p[d++]=c;
            }
            if(!ok)break;
            int id=sid(d,p);
            if(!top[0][id])must|=1<<i;
            if((link[i]=top[1][id]))can|=1<<i;
            if(must&~can)ok=false;
        }
        if(!ok)continue;
        count[2]++;
        bool numeric=false,pass=false;
        for(int b=8;b<=22 && !pass;b+=2)for(int s=0;s<=9 && !pass;s++){
            int h=b-1-s,t=e-20-b/2+s;
            if(h<pc(must)||h>pc(can)||t<10||t>16||41*b+b*b+184>2*e*b)continue;
            numeric=true;
            int more=can&~must;
            for(int q=more;;q=(q-1)&more){
                int H=q|must;
                if(pc(H)==h){
                    bool good=true;
                    for(int i=0;i<13 && good;i++){
                        int heavy=pc(a[i]&H);
                        if((H>>i)&1){
                            // Every nine has link size at most link[i] and at least ten.
                            if(20+b/2+10>e+heavy+min(s,9-pc(a[i])))good=false;
                        }else{
                            int light=pc(a[i]&~H);
                            if(8-light<2)good=false;
                            for(int z=a[i]&~H;z;z&=z-1){
                                int r=a[__builtin_ctz(z)]&a[i];
                                if(pc(r)>3||pc(r&~H)>1){good=false;break;}
                            }
                        }
                    }
                    if(good){pass=true;break;}
                }
                if(!q)break;
            }
        }
        count[3]+=numeric; count[4]+=pass;
        if(pass && !Screen{}.run(a))count[5]++;
    }
    for(int i=0;i<6;i++)cout<<(i?" ":"")<<count[i];
    cout<<endl;
}
