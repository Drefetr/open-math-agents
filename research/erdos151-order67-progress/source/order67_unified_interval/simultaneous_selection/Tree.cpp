// Simultaneous deletion thresholds on the recomputed edge union.
// Adapted from order67_lower33/UpperFloor.cpp. No LP solver needed.
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cassert>
using namespace std;
constexpr int EMAX=82, TMAX=34, JMAX=EMAX/8;
constexpr int T[]={338,324,310,296,282,270,256,243,231,219,208,195,185};
constexpr int inf=10000000;
static int F[JMAX+1][TMAX+1][EMAX+1][5*TMAX+1];
static int MIN_ORDER,drop[6][13];
constexpr int theta[14]={0,0,0,0,0,0,0,0,0,0,6,16,30,44}, K=29, delta=14;
int terminalLoss[13];
int cost(int q,int y){
    return (16+4*y-2*q)*K+(5-y)*delta;
}
void tables() {
    // Goedgebeur and Radziszowski (2013), Table 9, e(3,13;n) from n=41
    int row[]={91,97,104,112,120,128,136,146,157,167,177,189,200,212,223,234,247,260,275,289,303,319,334,350,365,381};
    int R[]={178,190,201,213,225,237,250,261};for(int i=0;i<8;i++)row[10+i]=R[i];
    for(int j=0;j<=JMAX;j++){
        int n=67-j,best=0;
        for(int a=0;2*a<n;a++) {
            int k=inf;
            for(int i=0;i<=13;i++)k=min(k,i*i+row[n-1-i-41]-a*i);
            if(k>0)best=max(best,(k*n+n-2*a-1)/(n-2*a));
        }
        assert(T[j]==best);
        if(!j) continue;
        for(int i=1;i<14;i++)assert(theta[i-1]<=theta[i] && theta[i]-theta[i-1]<=delta);
        int f[14],h[14];
        for(int i=0;i<=13;i++){
            f[i]=2*(i*i+row[n-1-i-41])-n*i;
            h[i]=2*K*i-theta[i];
        }
        int r=0;
        for(int i=0;i<14;i++)for(int l=i+1;l<14;l++){
            int a=h[l]-h[i],b=f[i]-f[l];
            if(a<0||b<=0)continue;
            int k=inf;
            for(int u=0;u<14;u++)k=min(k,h[u]*b+f[u]*a);
            r=max(r,(k*n+b-1)/b);
        }
        terminalLoss[j]=(1336-52*j)*K-r;
        assert(r>0);
    }
    // c lost live vertices, a of them with positive excess; r=c-a light.
    for(int q=0;q<=5;q++)for(int c=1;c<=12;c++){
        int z=inf;
        for(int a=(q>0);a<=c-(q==0);a++){
            int s=a+q-(q>0),r=c-a;
            int ll=min({r*(r+1)/4,3*r,r*(r-1)/2});
            int m=min(c*c/3,a*a/3+a*r+ll);
            int x=max({8+s,8*c+2*s-2*m,s+8*r-2*ll-a*r});
            z=min(z,x+x%2);
        }
        assert(z>=max(8+q,8*c+2*q-2*(c*c/3)));
        drop[q][c]=z;
        assert(z+c>=9+2*q);
    }
}
struct State {
    int t,e,d;
    int cap[6][6][14]; // smallest upper bound on total cost, given q,y and c>=1+l
    bool test(int bound,int mode){
        int z[6][6];
        for(int q=0;q<=5;q++)for(int y=q;y<=5;y++){
            int l=(mode==0 ? 0 : mode==1 && !q ? 6 : 8+q);
            while(l>=0 && cap[q][y][l]<=bound)--l;
            int out=mode==0 ? 0 : q==0 ? 8 : q==1 && mode==2 ? 4 : 0;
            z[q][y]=(l<0 ? -inf : 12*(l-out));
        }
        // Upper support lines for 12*(incoming-outgoing)-b*y.
        for(int b:{0,12,24,36,48,60,72,96,120,180,360,2400,1,2,3,4,5,6,7,8,9,
                   10,11,14,15,16,18,20,21,27,30,32,40,42,54,64,84,108,144}){
            int u[6],rhs=-b*d;
            for(int q=0;q<=5;q++){
                u[q]=-inf;
                for(int y=q;y<=5;y++)u[q]=max(u[q],z[q][y]-b*y);
            }
            bool possible=false;
            for(int q=0;q<=5 && q*t<=e;q++)if(u[q]>-inf){
                if(q*t==e){if(t*u[q]>=rhs)possible=true;}
                else for(int p=q+1;p<=5;p++)if(p*t>=e && u[p]>-inf)
                    if((p*t-e)*u[q]+(e-q*t)*u[p]>=(p-q)*rhs)possible=true;
            }
            if(!possible)return true;
        }
        return false;
    }
    int modes;
    bool ok(int v){
        for(int i=modes;i>=0;i--)if(test(v,i))return true;
        return false;
    }
    int compute(int j){
        assert(j<JMAX);
        int terminal=terminalLoss[j+1];
        int lo=inf,hi=-inf;
        for(int q=0;q<=5;q++)for(int y=q;y<=5;y++){
            int h=terminal,dd=d+5-2*y;
            for(int c=t-MIN_ORDER;c>=1;c--){
                int ee=e-drop[q][c];
                if(ee>=12){
                    assert(j+1<=JMAX && dd>=0 && 8*(j+1)+ee<=EMAX);
                    h=max(h,(int)F[j+1][t-c][ee][min(dd,5*(t-c))]);
                }
                if(c<=14)cap[q][y][c-1]=cost(q,y)+h;
            }
            for(int l=t-MIN_ORDER;l<=13;l++)cap[q][y][l]=cost(q,y)+terminal;
            lo=min(lo,cost(q,y)+terminal);
            hi=max(hi,cost(q,y)+h);
        }
        lo--;
        while(hi>lo+1){
            int mid=(lo+hi)/2;
            if(ok(mid))hi=mid;
            else lo=mid;
        }
        assert(ok(hi));
        return hi;
    }
};
int main(int argc,char**argv){
  assert(argc==2);
  MIN_ORDER=atoi(argv[1]);assert(22<=MIN_ORDER && MIN_ORDER<=25);
  tables();
  assert(terminalLoss[1]==12);
  State st;
  puts("a,E,D,L,weightOnly");
  for(int t=MIN_ORDER;t<=TMAX;t++)for(int e=0;e<=EMAX;e++)for(int d=0;d<=5*t;d++){
    for(int j=0;8*j+e<=EMAX;j++){
      int z=-inf;
      if(e)z=max(z,F[j][t][e-1][d]);
      if(d)z=max(z,F[j][t][e][d-1]);
      if(2*e>t && e%2==0 && d>=e){
        st.t=t;st.e=e;st.d=d;st.modes=2;
        int l=st.compute(j);
        if(!j){
          st.modes=0;
          int weak=st.compute(0);
          assert(l<=weak);
          printf("%d,%d,%d,%d,%d\n",t,e,d,l,weak);
        }
        z=max(z,l);
      }
      F[j][t][e][d]=z;
    }
  }
}
