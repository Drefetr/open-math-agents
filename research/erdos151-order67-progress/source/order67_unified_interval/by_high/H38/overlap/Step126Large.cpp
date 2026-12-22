// Adapted from ../../H39/StepLarge.cpp. Large-root bound at M=126.
#include <bits/stdc++.h>
using namespace std;
using LL=long long;
int pc(int x){return __builtin_popcount((unsigned)x);}
LL A,B,C,rate[2][5][2],moment[5][4];
constexpr int M=126;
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
   extras+=max(c,(force>>k)&1)+(d==11?max(c-1,0):0);
 }
 maxq[u]=min(M-67-d-7*pc(z)+pc(u)+edges[z]-fee,cap-extras);
}
LL best[13],cases[13],bad[13],cnt[13];
LL value(int L,int f,int possible,int all){
 int l=pc(L),j=d-l-f;
 LL sum=0;
 for(int a=L;a;a&=a-1){
   int i=__builtin_ctz(a),p=pc(g[i]);
   sum+=p*moment[wt][0]+pc(g[i]&L)*moment[wt][1];
   if(p==2 && (possible>>i&1))sum+=moment[wt][2];
   if(all>>i&1)sum+=moment[wt][3];
 }
 return sum+A-B*wt+C*(2*t-3*d)+l*rate[0][wt][0]+j*rate[1][wt][0]
   +pc(L&possible)*rate[0][wt][1]
   +min(j,pc(possible&~(L|force)))*rate[1][wt][1];
}
void check(int L){
 int H=full^L,q=pc(H);
 if(q+pc(force)>cap||q<2)return;
 cases[d]++;
 // All possible supplies, before any link tests.
 int f=q==2?2:pc(force);
 LL v=value(L,f,full,full);
 if(v<0){best[d]=max(best[d],v);return;}
 // A failed position eliminates this mask without stronger tests.
 int supply=0,starts=0;
 int canDrop=0;
 for(int u=H;;u=(u-1)&H){
    prepare(u);
    if(maxq[u]>=q)canDrop|=full^u;
    if(canDrop==full||!u)break;
 }
 if(canDrop!=full){
   for(int a=full^canDrop;a;a&=a-1){
      int z=a&-a,old;
      do{
        old=z;
        for(int b=L&~z;b;b&=b-1)if(g[__builtin_ctz(b)]&z)z|=b&-b;
      }while(old!=z&&pc(z)<=d-8);
      if(!strong(full^z))return;
   }
 }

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
 int all=0;
 for(int a=L;a;a&=a-1){
    int i=__builtin_ctz(a);
    if(strong(full^((1<<i)|g[i])))all|=1<<i;
 }
 v=value(L,f,supply,all);
 if(v<0){best[d]=max(best[d],v);return;}

 if(starts){
   int lower[12];fill(lower,lower+d,20);
   for(int u=H;;u=(u-1)&H){
     prepare(u);
     int z=full^u;
     if(maxq[u]>=q){
       for(int a=z&starts;a;a&=a-1){
         int i=__builtin_ctz(a);
         if(27-pc(z)-(7+((H>>i)&1)+((force>>i)&1)-pc(g[i]&z))>=11)
             lower[i]=min(lower[i],pc(required[u]));
       }
     }
     if(!u)break;
   }
   for(int a=starts;a;a&=a-1)f=max(f,lower[__builtin_ctz(a)]);
   if(f>q||f+q>cap)return;
 }
 v=value(L,f,supply,all);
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
    while(row>>m)g[d++]=m;
    if(d<10)continue;
    assert(d<=12);
    cnt[d]++;wt=d-8;cap=d==10?17:d==11?16:8;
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

 for(int i=10;i<=12;i++){
   cout<<i<<" "<<cnt[i]<<" "<<cases[i]<<" "<<bad[i]<<" "<<best[i]<<endl;
   assert(cnt[i]>0 && bad[i]==0 && best[i]<0);
 }
}
