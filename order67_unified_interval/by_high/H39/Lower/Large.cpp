// Independent large-star check. Usage: Large CATALOGUE PRICE
#include<bits/stdc++.h>
using namespace std;
using L=long long;
int countb(int u){return __builtin_popcount(u);}
int bitpos(int u){return __builtin_ctz(u);}
#define FOR(z,u) for(int z=(u);z;z&=z-1)
using key=array<int,4>;
map<key,L> prices;
int g[12],N,T,all,lightable,must,cap,forcepop;
int ed[4096],status[4096];
L tally[3][6],best[3];
int A,B,C;
L moment[4],y8,y8sup,y9,y9sup;
bool pass(int kept){
 if(countb(kept)<8||ed[kept]<10)return false;
 if(!status[kept]){
   status[kept]=1;
   int rem=kept&(kept-1);
   for(int x=rem;x;x=(x-1)&rem){
      if(ed[x]+ed[kept-x]<2){status[kept]=-1;break;}
   }
 }
 return status[kept]>0;
}
void eval(int white){
 int id=N-10;
 int dark=all-white;
 int q=countb(dark);
 if(q<2||q+forcepop>cap)return;
 ++tally[id][0];
 int f=q==2?2:forcepop;
 int l=N-q;
 int sum=0,p2=0;
 FOR(x,white){
    int d=countb(g[bitpos(x)]);
    sum+=d;p2+=d==2;
 }
 L partial=A-B*(N-8)+C*(2*T-3*N)+l*y8+sum*moment[0]+ed[white]*2*moment[1];
 L optimistic=partial+l*(y8sup+moment[3])+p2*moment[2]+(q-f)*(y9+y9sup);
 if(optimistic<0){best[id]=max(best[id],optimistic);return;}
 ++tally[id][1];
 int supplies=0;
 for(int i=0;i<N;i++){
    int h=1<<i; bool eight=h&white;
    if(eight && moment[3] && pass(all & ~h & ~g[i]))partial+=moment[3];
    if(pass(all & ~h & ~(g[i]&white))){
        if(eight)partial+=y8sup+(countb(g[i])==2)*moment[2];
        else if(!(must&h))supplies++;
    }
 }
 auto score=[&](){return partial+(q-f)*y9+min(q-f,supplies)*y9sup;};
 if(score()<0){best[id]=max(best[id],score());return;}
 ++tally[id][2];
 int starts=0;
 for(int i=0;i<N;i++){
    int drop=1<<i;
    int pending=drop;
    while(pending && countb(drop)<=N-8){
       int j=bitpos(pending);pending^=1<<j;
       pending|=(g[j]&white&~drop);
       drop|=pending;
    }
    if(!pass(all-drop))starts|=1<<i;
 }
 if(starts){
   ++tally[id][3];
   int low[12]; fill(low,low+12,20);
   for(int keep=dark;;keep=(keep-1)&dark){
       int gone=all-keep;
       int losses=N+7*countb(gone)-ed[gone]+countb(dark&gone)+countb(must&gone);
       if(losses<=59){
          int cost=countb(dark&gone)+countb(must&gone);
          int num=countb(must&gone);
          FOR(a,keep){
             int i=bitpos(a);
             int w=max(1+countb(gone&g[i]),1+int(bool((1<<i)&must)));
             if(w>4){cost=100;break;}
             num+=(w>1);
             cost+=w+(N==11?max(0,w-2):0);
          }
          if(cost<=cap){
            FOR(b,gone&starts){
              int i=bitpos(b);
              int outside=27-countb(gone)-7-bool((1<<i)&dark)-bool((1<<i)&must)+countb(gone&g[i]);
              if(outside>=11)low[i]=min(low[i],num);
            }
          }
       }
       if(!keep)break;
   }
   FOR(a,starts)f=max(f,low[bitpos(a)]);
   if(f>q||q+f>cap)return;
 }
 ++tally[id][4];
 best[id]=max(best[id],score());
 if(score()>=0){cerr<<"fail "<<N<<" "<<white<<" "<<f<<" "<<score()<<endl;exit(1);}
}
int main(int argc,char **argv){
 assert(argc==3);
 ifstream p(argv[2]), c(argv[1]);
 assert(p && c);
 int a,b,h,r,rate;
 while(p>>a>>b>>h>>r>>rate)prices[{a,b,h,r}]=rate;
 A=prices[{-1,0,0,0}];B=prices[{-2,0,0,1}];C=prices[{-3,0,0,1}];
 assert(28*A-28*B+6*C==32934);
 fill(best,best+3,LLONG_MIN);
 string line; int nsave=0;
 while(getline(c,line)){
    istringstream row(line);N=0;int x;
    while(row>>x){assert(N<12);g[N++]=x;}
    if(N<10)continue;
    ++tally[N-10][5]; all=(1<<N)-1;
    if(nsave!=N){
       cap=N==10?17:N==11?16:8; nsave=N;
       for(int j=0;j<4;j++)moment[j]=prices[{-4,N-8,j,j>=2}];
       y8=prices[{0,N-8,0,1}];y8sup=prices[{0,N-8,1,1}];
       y9=prices[{1,N-8,0,1}];y9sup=prices[{1,N-8,1,1}];
    }
    lightable=must=0;
    for(int i=0;i<N;i++){
      int d=countb(g[i]);
      if(d<=4)lightable|=1<<i; else if(d>=6)must|=1<<i;
    }
    forcepop=countb(must);
    if(N-countb(lightable)+forcepop>cap)continue;
    for(int u=1;u<=all;u++){
       status[u]=0;
       int last=31-__builtin_clz(u);
       ed[u]=ed[u-(1<<last)]+countb(u&g[last]);
    }
    T=ed[all];
    for(int w=0;;){
       eval(w);
       if(w==lightable)break;
       w=(w-lightable)&lightable;
    }
 }
 const int catalogues[]={882,14002,278316};
 const int counts[]={732327,18847722,503440487};
 for(int i=0;i<3;i++){
    cout<<10+i<<" "<<best[i];
    for(auto z:tally[i])cout<<" "<<z;
    cout<<endl;
    assert(tally[i][0]==counts[i] && tally[i][5]==catalogues[i] && best[i]<0);
 }
}
