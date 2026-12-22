#include <array>
#include <bitset>
#include <cassert>
#include <fstream>
#include <iostream>
#include <vector>
#include <algorithm>
using namespace std;
#ifdef NDEBUG
#error Enable assertions
#endif

int pc(int x) {return __builtin_popcount(x);}
struct Choice {int mask, base, limit;};
int n,g[10],p[10],t;
vector<Choice> choices;

// A bit in u corresponds to a free edge. Every other edge must be blue.
void lock_sets(){
    vector<pair<int,int>> E;
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(g[i]>>j&1)E.emplace_back(i,j);
    assert(E.size()==unsigned(t)&&t<=16);
    int N=1<<t;
    vector<int> ok(N);
    for(int s=0;s<(1<<n);s++){
        int ones=0,free=0,k=0;
        for(auto [x,y]:E){
            if((s>>x&1)!=(s>>y&1))free|=1<<k;
            else if(!(s>>x&1))ones|=1<<k;
            k++;
        }
        int z=free;
        while(true){ok[z|ones]=1;if(!z)break;z=(z-1)&free;}
    }
    for(int b=0;b<t;b++)for(int z=0;z<N;z++)if(z>>b&1)ok[z]&=ok[z^(1<<b)];
    choices.clear();
    for(int x=0;x<(1<<n);x++){
        int u=N-1,c=0;
        for(int i=0;i<n;i++)if(x>>i&1)c+=7-p[i];
        for(int j=0;j<t;j++)if(x>>E[j].first&1&&x>>E[j].second&1)u^=1<<j;
        if(!ok[u])continue;
        int maxcap=(pc(x)<=4||t-pc(u)<=3)?27:21;

        bool prev=false;
        for(auto W:choices)if((x&W.mask)==W.mask){prev=true;break;}
        if(!prev)choices.push_back({x,c,maxcap});
    }
}

// Return the least M which is not excluded, or 109 for no survivor.
int least(int m,int f,int five){
    int s=pc(m)+pc(f);
    int d=n==10?max(1,4-(28+s-2*t)):1;
    int ret=105;
    for(auto [x,c,limit]:choices){
        c+=pc(m&x)+pc(f&x);

        int rem=((1<<n)-1)^x,z=rem&(~m|(five&~f));
        while(z!=rem){
            int last=z;
            for(int w=rem^z;w;w&=w-1){
                int i=__builtin_ctz(w);
                if(pc(g[i]&z)>=(f>>i&1)+1)z|=1<<i;
            }
            if(last==z)break;
        }
        // A monochromatic P3 extends through order 18, before enlargement.
        if(pc(x)==3){
            int miss=4-pc(z);
            if(miss<0)return 109;
            int contacts=0,allowance=0;
            for(int i=0;i<n;i++)if(z>>i&1)contacts+=7-p[i]+(m>>i&1)+(f>>i&1);
            for(int r=1;r<=miss;r++)
                allowance=max(allowance,r*pc(z)-max(0,r*d-2*(r*r/3)));
            ret=max(ret,96+(contacts-allowance+n-8+s+1)/2);
        }
        // Retain the same deletions but enlarge the blue prescription
        // by all unpeeled positions. Recompute its crossing allowance.
        if(z!=rem){
            int u=rem^z;
            x|=u;
            rem=z;
            int E=0;
            for(int i=0;i<n;i++)if(x>>i&1){
                if(u>>i&1)c+=7-p[i]+(m>>i&1)+(f>>i&1);
                E+=pc(g[i]&x);
            }
            limit=(E<=6||pc(x)<=4)?27:21;
        }
        int best=109;
        for(int r=0;r<=13-n;r++){
            int w=23-n-r;
            int L=max((r*d+1)/2,r*d-r*(r-1)/2);
            int P=max(0,r*d-2*(r*r/3));
            if(w==10&&c<30)continue;
            if(w==11&&c<=limit)continue;
            int extra=(w==10||(w==11&&limit==27))?12:0;
            int first=8*n-t+s+L+(8*w+extra-c+1)/2;
            if(w==10)first=max(first,8*n-t+s+L+31);
            int second=96+(7*n+s-2*t-c+n-8+s+extra-r*pc(rem)+P+1)/2;
            best=min(best,max(first,second));
        }
        ret=max(ret,best);
        if(ret>108)return 109;
    }
    return ret;
}
bool kept[934][1024],light[68][512];
bitset<1024> gone[934][1024];
long long bins[17][11][5][5],cnt[11][5];
int main(int argc,char **argv){
    assert(argc==3);
    ifstream links("links19.txt"),keep("kept40.txt"),marks("marks23.txt"),zero("removed");
    int id,m,h,f;
    while(keep>>id>>t>>m)kept[id][m]=1;
    while(marks>>id>>n>>t>>h>>m)light[id][m]=1;
    while(zero>>id>>n>>t>>h>>m)gone[id][m].set(0);
    assert(keep.eof()&&marks.eof()&&zero.eof());
    for(auto name:{"removed.pairs","removed.two","removed42.txt","removed44.txt"}){
        ifstream rem(name);
        while(rem>>id>>n>>t>>h>>m>>f){
            if(n==10&&h==3&&string(name)=="removed44.txt")gone[id][m].set();
            else gone[id][m].set(f);
        }
        assert(rem.eof());
    }
    ofstream out(argv[1]),stats(argv[2]);
    for(int id=0;id<934;id++){
        assert(links>>n);assert(n>=8&&n<=10);
        int five=0,four=0;t=0;
        for(int i=0;i<n;i++){
            assert(links>>g[i]);p[i]=pc(g[i]);t+=p[i];
            if(p[i]==5)five|=1<<i;
            if(p[i]==4)four|=1<<i;
        }
        t/=2;
        if(t>16||t<10||(n==10&&t==10))continue;
        lock_sets();
        for(int m=0;m<(1<<n);m++){
            int h=pc(m);
            if(five&~m)continue;
            if(n<=9&&!light[id][m])continue;
            if(n==8&&(four&~m))continue;
            if(n==10&&(h<3||(t>=14&&h<=6&&!kept[id][m])))continue;
            int weak=0;for(int i=0;i<n;i++)if(!(m>>i&1)&&p[i]==2&&(g[i]&~m))weak++;
            for(int f=m;;f=(f-1)&m){
                int k=pc(f),s=h+k,j=h-k;
                bool pass=s<=21-n&&!gone[id][m][f];
                if(n==8){
                    pass&=h>=4||k>=2;
                    if(!k)pass&=h==8||(h==7&&(id==3||id==4)&&p[__builtin_ctz(255^m)]==2);
                }
                if(n==9)pass&=!(five&~f)&&t-s<=10&&(k||h>=3)&&(k||h!=3||t<=12);
                if(n==10)pass&=k<=4&&(s!=11||k==1)&&(s!=10||k<=2)&&t-s<=11&&(t-s<11||h>=4)&&2*t+weak<=28+s;
                if(pass){
                    int low=least(m,f,five);
                    cnt[n][low-105]++;
                    if(n==10)bins[t][j][k][low-105]++;
                    if(low<=108)out<<id<<" "<<n<<" "<<t<<" "<<m<<" "<<f<<" "<<low<<"\n";
                }
                if(!f)break;
            }
        }
    }
    assert(!(links>>n));
    for(int t=11;t<=16;t++)for(int j=0;j<=10;j++)for(int k=0;k<=4;k++){
        stats<<t<<" "<<j<<" "<<k;
        for(auto count:bins[t][j][k])stats<<" "<<count;
        stats<<endl;
    }
    for(int n=8;n<=10;n++){
        cout<<n;
        for(auto x:cnt[n])cout<<' '<<x;
        cout<<endl;
    }
    assert(stats&&out);
}
