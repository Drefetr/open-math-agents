// Exact comparison-width propagation for 30..43 highs; modified from the branch at 3522d2c6.
// Build through Verify.py. Enforce the comparison, link and cut inputs here.
#define ULTRA
#define NINE
#define STRICTCUT
// Assertions are part of this verifier.
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cassert>
using namespace std;
constexpr int EMAX=102, TMAX=37, JMAX=EMAX/8;
#ifdef ULTRA
constexpr int T[]={338,324,310,296,282,270,256,243,231,219,208,195,185};
#elif defined(IMPROVED)
constexpr int T[]={335,322,308,295,281,268,256,243,231,219,208,195,185};
#elif defined(T56)
constexpr int T[]={335,322,308,295,281,268,255,242,230,219,208,195,185};
#else
constexpr int T[]={334,321,308,295,281,268,255,242,230,219,208,195,185};
#endif
constexpr int inf=10000000;
static int F[JMAX+1][TMAX+1][EMAX+1][5*TMAX+1];
static int U=TMAX,drop[6][21];
constexpr int theta[14]={0,0,0,0,0,0,0,0,0,0,6,16,30,44}, K=29, delta=14;
int terminalLoss[13];
int cost(int q,int y){
#ifdef WEIGHTED
    return (16+4*y-2*q)*K+(5-y)*delta + (y-q)*(delta/2);
#else
    return 16+4*y-2*q;
#endif
}
void tables() {
    // Goedgebeur and Radziszowski (2013), Table 9, e(3,13;n) from n=41
    int row[]={91,97,104,112,120,128,136,146,157,167,177,189,200,212,223,234,247,260,275,289,303,319,334,350,365,381};
#ifdef ULTRA
    int R[]={178,190,201,213,225,237,250,261};for(int i=0;i<8;i++)row[10+i]=R[i];
#elif defined(IMPROVED)
    // Three refinements from Order67LowerFloors.md, proved separately.
    row[51-41]=178; row[56-41]=235; row[58-41]=261;
#elif defined(T56)
    row[56-41]=235;
#endif
#if defined(T56) || defined(IMPROVED)
    // Weighted terminal bound in both painted comparisons for e <= 29.
    constexpr int theta[]={0,0,0,0,0,0,0,0,0,0,0,3,7,14};
    constexpr int a[]={0,1,49,13}, b[]={1,2,96,25}, c[]={0,506,23591,5980};
    constexpr int offset[]={0,46,43,32}, total[]={0,81,113,137};
    for(int j=1;j<=3;j++){
        int n=67-j;
        for(int i=0;i<=13;i++){
            int f=2*(i*i+row[n-1-i-41])-n*i;
            assert(b[j]*(26*i-theta[i])+a[j]*f>=c[j]);
            if(i) assert(theta[i-1]<=theta[i] && theta[i]<=theta[i-1]+7);
        }
        assert(c[j]*n >= b[j]*(52*T[j]-offset[j]));
        assert(total[j]==offset[j]+35*j && total[j]>=total[j-1]);
    }
#endif
    for(int j=0;j<=JMAX;j++){
        int n=67-j,best=0;
        for(int a=0;2*a<n;a++) {
            int k=inf;
            for(int i=0;i<=13;i++)k=min(k,i*i+row[n-1-i-41]-a*i);
            if(k>0)best=max(best,(k*n+n-2*a-1)/(n-2*a));
        }
        assert(T[j]==best);
        #ifdef WEIGHTED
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
#else
        terminalLoss[j]=1336-52*j-4*T[j];
#endif
    }
    // c lost live vertices, a of them with positive excess; r=c-a light.
    for(int q=0;q<=5;q++)for(int c=1;c<=20;c++){
        int z=inf;
        for(int a=(q>0);a<=c-(q==0);a++){
            int s=a+q-(q>0),r=c-a;
            int ll=min({r*(r+1)/4,3*r,r*(r-1)/2});
            int m=min(c*c/3,a*a/3+a*r+ll);
            int x=max({8+s,8*c+2*s-2*m,s+8*r-2*ll-a*r});
            z=min(z,x+x%2);
        }
        assert(z>=max(8+q,8*c+2*q-2*(c*c/3)));
#ifdef STRICTCUT
        if(c>=3 && c<=17)z=max(z,16);
#endif
        drop[q][c]=z;
    }
}
struct State {
    int t,e,d;
    int cap[6][6][14]; // smallest upper bound on total cost, given q,y and c>=1+l
    int z[6][6]; // upper bound on component-averaged charge if candidate fails; -1 if successful.
    bool test(int v,bool extra){
        int u[6];
        for(int q=0;q<=5;q++)for(int y=q;y<=5;y++){
            int l=extra ? 8+q : (q ? 8+q : 10);
            while(l>=0 && cap[q][y][l]<=v) --l;
            z[q][y]=(l<0 ? -1 : extra ? 16 + 2*(l-(q==0?8:q==1?4:0)) : q ? 2*(l+8) : min({2*l,l+2,12}));
        }
        // Suppose all fail. Assign 2*number of light neighbours plus 16 if positive q.
        // Replace each light charge by the component average. The sum is still 16t.
        // For each b use 3*charge-b*y. Interpolate at mean q=e/t, with at most U positive q.
        for(int b : {0,6,12,18,24,36,48,72,108,168,300,1200,10000,1,2,3,4,5,8,9,10,15,21,27,30,33,42,54,60,66,84,96,120}){
            constexpr int absent=-100000;
            for(int q=0;q<=5;q++){
                int best=absent;
                for(int y=q;y<=5;y++)if(z[q][y]>=0)best=max(best,3*z[q][y]-b*y);
                u[q]=best;
            }
            bool bad=false;
            // Either <=2 indices at mean e/t, or exactly U positive indices by mass
            // and <=2 different positive values of q. Testing both covers the extrema.
            int rhs=48*t-b*d;
            for(int q=0;q<=5&&q*t<=e&&!bad;q++)if(u[q]>absent){
                if(q*t==e) bad=(q==0||t<=U) && t*u[q]>=rhs;
                else for(int p=q+1;p<=5;p++)if(p*t>=e&&u[p]>absent){
                    if(q ? U<t : U*p<e) continue;
                    if((p*t-e)*u[q]+(e-q*t)*u[p]>=(p-q)*rhs){bad=true;break;}
                }
            }
            if(!bad && U<t && u[0]>absent){
                rhs-=(t-U)*u[0];
                for(int q=1;q<=5&&q*U<=e&&!bad;q++)if(u[q]>absent){
                    if(q*U==e)bad=U*u[q]>=rhs;
                    else for(int p=q+1;p<=5;p++)if(p*U>=e&&u[p]>absent){
                        if((p*U-e)*u[q]+(e-q*U)*u[p]>=(p-q)*rhs){bad=true;break;}
                    }
                }
            }
            if(!bad)return true;
        }
        return false;
    }
    bool ok(int v){
#ifdef NINE
        // Every light vertex has eight forcing neighbours, every nine at least four.
        if(test(v,true))return true;
#endif
        return test(v,false);
    }
    int compute(int j){
        assert(j<JMAX);
        int terminal=terminalLoss[j+1];
        int lo=inf,hi=-inf;
        for(int q=0;q<=5;q++)for(int y=q;y<=5;y++){
            int h=terminal,dd=d+5-2*y;
            for(int c=t-24;c>=1;c--){
                int ee=e-drop[q][c];
                if(ee>=8){
                    assert(j+1<=JMAX && dd>=0 && 8*(j+1)+ee<=EMAX);
                    h=max(h,(int)F[j+1][t-c][ee][min(dd,5*(t-c))]);
                }
                if(c<=14)cap[q][y][c-1]=cost(q,y)+h;
            }
            for(int l=t-24;l<=(q ? 8+q : 10);l++)cap[q][y][l]=cost(q,y)+terminal;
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
  assert(argc<=2);
  if(argc==2) U=atoi(argv[1]);
  assert(1<=U && U<=TMAX);
  tables();
  State st;
  puts("t,E,D,loss");
  for(int t=24;t<=TMAX;t++)for(int e=0;e<=EMAX;e++)for(int d=0;d<=5*t;d++){
    for(int j=0;j*8+e<=EMAX;j++){
        int bound=-inf;
        if(e>=8&&e%2==0&&e<=d&&e>=14&&1524*e>=760*t&&e<=5*U&&2*t<=10*U+e){
            st.t=t;st.e=e;st.d=d;
            bound=st.compute(j);
        }
        if(d) bound=max(bound,(int)F[j][t][e][d-1]);
        if(e) bound=max(bound,(int)F[j][t][e-1][d]);
        assert(bound>=-inf&&bound<inf);
        F[j][t][e][d]=bound;
    }
    if(e<=d && F[0][t][e][d]!=-inf){
        int loss=F[0][t][e][d];
#ifndef ULTRA
        assert(2*(t+e)+19*d-10*loss>=50);
#endif
        printf("%d,%d,%d,%d\n",t,e,d,loss);
    }
  }
}
