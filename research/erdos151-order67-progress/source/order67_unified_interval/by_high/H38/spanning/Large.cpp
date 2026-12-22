// Adapted from ../../H39/StepLarge.cpp. Large-root bound at M≤129.
#include <bits/stdc++.h>
using namespace std;
using LL=long long;
int pc(int x){return __builtin_popcount((unsigned)x);}
LL A,B,C,rate[2][5][2],moment[5][2];
constexpr int M=129;
int d,cap,full,g[12],force,wt,t;
int edges[4096],valid[4096];
bool strong(int kept){
 if(pc(kept)<8)return false;
 if(valid[kept])return valid[kept]>0;
 for(int a=kept;a;a=(a-1)&kept)if(edges[a]+edges[kept^a]<=1){
   valid[kept]=-1;return false;
 }
 valid[kept]=1;return true;
}
// For U retained and q heavy positions, feasibility bounds are affine in q.
int maxq[4096],required[4096],stamp[4096],epoch;
void prepare(int u){
 if(stamp[u]==epoch)return;
 stamp[u]=epoch;
 int z=full^u,fee=pc(force&z),extras=fee;
 required[u]=force;
 for(int a=u;a;a&=a-1){
   int k=__builtin_ctz(a),c=pc(g[k]&z);
   if(c>3){maxq[u]=-1;return;}
   if(c)required[u]|=1<<k;
   extras+=max(c,(force>>k)&1);
 }
 maxq[u]=min(M-67-d-7*pc(z)+pc(u)+edges[z]-fee,cap-extras);
}
LL best[13],cases[13],bad[13],cnt[13];
LL value(int L,int f,int possible){
 int l=pc(L),j=d-l-f;
 LL sum=0;
 for(int a=L;a;a&=a-1){
   int i=__builtin_ctz(a),p=pc(g[i]);
   sum+=p*moment[wt][0]+pc(g[i]&L)*moment[wt][1];
 }
 return sum+A-B*wt+C*(2*t-3*d)+l*rate[0][wt][0]+j*rate[1][wt][0]
   +pc(L&possible)*rate[0][wt][1]
   +min(j,pc(possible&~(L|force)))*rate[1][wt][1];
}
void check(int L){
 int H=full^L,q=pc(H);
 if(q+pc(force)>cap)return;
 cases[d]++;
 // All possible supplies, before any link tests.
 int f=pc(force);
 LL v=value(L,f,full);
 if(v<0){best[d]=max(best[d],v);return;}
 int supply=0,starts=0;
 for(int i=0;i<d;i++){
   int z=(1<<i)|(g[i]&L);
   if(strong(full^z))supply|=1<<i;
   int prev;
   do{
     prev=z;
     for(int a=L&~z;a;a&=a-1)if(g[__builtin_ctz(a)]&z)z|=a&-a;
   }while(z!=prev&&pc(z)<=d-8);
   if(!strong(full^z))starts|=1<<i;
 }
 v=value(L,f,supply);
 if(v<0){best[d]=max(best[d],v);return;}

 if(starts){
   int lower[12];fill(lower,lower+d,20);
   for(int u=H;;u=(u-1)&H){
     prepare(u);
     int z=full^u;
     if(maxq[u]>=q){
       // A full closure must leave at least four prescribed vertices.
       for(int a=z&starts;a;a&=a-1){
         int i=__builtin_ctz(a);
         if(!u&&(L>>i&1)&&pc(g[i])>=4)continue;
         if(28-pc(z)-(7+((H>>i)&1)+((force>>i)&1)-pc(g[i]&z))>=11)
             lower[i]=min(lower[i],pc(required[u]));
       }
     }
     if(!u)break;
   }
   for(int a=starts;a;a&=a-1)f=max(f,lower[__builtin_ctz(a)]);
   if(f>q||f+q>cap)return;
 }
 v=value(L,f,supply);
 if(v>=0){if(!bad[d])cerr<<"candidate "<<d<<" "<<L<<" "<<f<<" "<<v<<" "<<t<<endl;bad[d]++;}
 best[d]=max(best[d],v);
}
int main(int argc,char**argv){
 assert(argc==3);
 ifstream p(argv[2]);
 int a,b,k,r; LL value;
 while(p>>a>>b>>k>>r>>value){
   if(a==-1)A=value;
   else if(a==-2)B=value;
   else if(a==-3)C=value;
   else if(a==-4)moment[b][k]=value;
   else if((a==0||a==1)&&b>=2)rate[a][b][k]=value;
 }
 fill(best,best+13,LLONG_MIN);
 ifstream input(argv[1]);string line;
 while(getline(input,line)){
    istringstream row(line);
    d=0;int m;
    while(row>>m){assert(d<12);g[d++]=m;}
    if(d<10)continue;
    assert(d<=12);if(d==12)continue;
    cnt[d]++;wt=d-8;cap=18;
    full=(1<<d)-1;force=0;t=0;int possible=0;
    for(int k=0;k<d;k++){
       int deg=pc(g[k]);t+=deg;
       if(deg<=4)possible|=1<<k;
       if(deg>5)force|=1<<k;
    }
    assert(!(t&1));t/=2;
    if(d-pc(possible)+pc(force)>cap)continue;
    ++epoch;fill(valid,valid+full+1,0);
    for(int z=1;z<=full;z++)edges[z]=edges[z&(z-1)]+pc(g[__builtin_ctz(z)]&z);
    for(int L=possible;;L=(L-1)&possible){
       check(L);
       if(!L)break;
    }
 }

 for(int i=10;i<=11;i++){
   cout<<i<<" "<<cnt[i]<<" "<<cases[i]<<" "<<bad[i]<<" "<<best[i]<<endl;
   assert(cnt[i]>0 && !bad[i] && best[i]<0);
 }
}
