// Adapted from ../../H39/StepSmall.cpp. Small-root bound at M=126.
#include <bits/stdc++.h>
using namespace std;
int pc(int m){return __builtin_popcount((unsigned)m);}
int n,g[9],D[9],full,heavy,forced,edges[512],starts;
constexpr int M=126;
using LL=long long;
LL A,B,C;
LL price[1<<19],extra[1<<19];
LL receive[2][5][2],moment[5][4],nine[1<<19];
LL maxscore[2]={LLONG_MIN,LLONG_MIN};


long long assignments[10],kept[10];

// The root must lose this neighbour. Can it keep all eight others?
bool survives(int v,int protect){
 if(n==8)return false;
 int m=full^(1<<v),light=0;
 for(int j=0;j<n;j++)if(j!=v&&!(protect>>j&1)){
   int loss=(g[j]>>v)&1;
   if(loss>D[j])return false;
   if(loss==D[j])light|=1<<j;
 }
 for(int j=0;j<n;j++)if(light>>j&1)
  if(pc(g[j]&m)>3||pc(g[j]&light)>1)return false;
 return true; // Cut test is checked separately.
}
int closeZ(int z){
 int old;
 do{
  old=z;
  for(int i=0;i<n;i++)if(pc(g[i]&z)>=D[i])z|=1<<i;
 }while(z!=old);
 return z;
}
// survive[v] records proven losses in a different start retaining v.
int survive[10];
bool possible(int z,int v){
 int lost=n-edges[z];
 for(int a=z;a;a&=a-1)lost+=7+D[__builtin_ctz(a)];
 if(pc(z)>=4){
   int bound=2+pc(g[v]&~z);
   if(survive[v]){
    int k=pc(g[v]&z&~survive[v]);
    bound=max(bound,k==0?10:k==1?6:2);
    if(!(g[v]&~survive[v]))bound=max(bound,10+pc(g[v]&~z));
   }
   if(M-lost<63+bound)return false;
 }
 return lost<=M-67 && 27-pc(z)-(7+D[v]-pc(g[v]&z))>=11;
}
void check(int s){
 ++assignments[n];
 int code[9]={};
 for(int i=0;i<n;i++){
  for(int a=g[i];a;a&=a-1)code[i]+=1<<(4*D[__builtin_ctz(a)]);
 }
 int must=0,all=0;
 int trigger=starts;
 for(int i=0;i<n;i++)if(!survives(i,0))trigger|=1<<i;
 int loss[9];
 for(int i=0;i<n;i++)loss[i]=closeZ(1<<i);
 fill(begin(survive),end(survive),0);
 bool change=true;
 while(change){
   change=false;
   for(int v=0;v<n;v++){
     if(!(trigger>>v&1))continue;
     int z=loss[v];
     if(!possible(z,v))return;
     for(int a=full^z;a;a&=a-1){
       if(possible(closeZ(z|(a&-a)),v))continue;
       must|=a&-a;
       int j=__builtin_ctz(a);
       if((g[j]&~z)==0)all|=1<<j;
       if((!survive[j]||pc(g[j]&survive[j])<pc(g[j]&z))){
         survive[j]=z;change=true;
       }
     }
   }
 }

 // Common failures in F = Q-x-z. All vertices in C are missing.
 for(int start=trigger;start;start&=start-1){
    int z=loss[__builtin_ctz(start)];
    if(pc(z)<4)continue;
    int dropped=n-edges[z];
    for(int b=z;b;b&=b-1)dropped+=7+D[__builtin_ctz(b)];
    int B0=M-dropped-67;
    assert(B0>=0);
    if(B0>2)continue;
    int C0=0;
    for(int a=trigger&z;a;a&=a-1)
        if(!(z & ~loss[__builtin_ctz(a)])) C0|=a&-a;
    int c=pc(C0),r=edges[C0]?5:4;
    int cap=99;
    for(int a=C0;a;a&=a-1){
       int v=__builtin_ctz(a),p=pc(g[v]);
       cap=min(cap,7+D[v]-p);
       int avail=(D[v]==4?8:D[v]==3?16:17)-(n-8);
       for(int b=g[v];b;b&=b-1)avail-=D[__builtin_ctz(b)];
       if(avail<0)return;
       if(c+r>8)cap=min(cap,avail/(c+r-8));
    }
    if(12-c<r)cap=0;
    int deficit=8*(27-pc(z))-2*(M-dropped);
    if(deficit-6*B0>cap*(8-r))return;
 }
 ++kept[n];
 // Direct scores before any sorting or coalescing.
 LL score=A-(n-8)*B+(2*edges[full]-3*n)*C;
 for(int i=0;i<n;i++){
   int w=D[i],h=code[i];
   bool demand=(must>>i)&1;
   if(n==8 && w==1){
     score+=price[h];
     if(demand)score-=extra[h];
   }
   if(n==9 && w==0){
     score-=price[h];
     if(!(starts>>i&1) && survives(i,full^g[i]))score+=extra[h];
   }
   if(n==9 && w==1){
     bool supply=!(starts>>i&1) && survives(i,full^g[i]);
     score+=(int(supply)-int(demand))*nine[h];
   }
   if(w>=2){
     if(n==8){
       int p=pc(g[i]);
       score-=p*moment[w][0]+(h%16)*moment[w][1]+(p==2&&demand)*moment[w][2];
       if(all>>i&1)score-=moment[w][3];
     }
     score-=receive[n-8][w][0];
     if(demand)score-=receive[n-8][w][1];
   }
 }
 maxscore[n-8]=max(maxscore[n-8],score);
 if(score>=0){cerr<<"nonnegative "<<n<<" "<<score<<" weight "<<s<<endl;
    for(int i=0;i<n;i++)cerr<<g[i]<<","<<D[i]<<" ";cerr<<endl;
    assert(false);
 }
}
void explore(int i,int s){
 if(s>17)return;
 if(i==n){check(s);return;}
 int lo=(heavy>>i&1)+(forced>>i&1);
 for(int k=lo;k<=((heavy>>i&1)?4:0);k++){
   D[i]=k;
   explore(i+1,s+k);
 }
}
int main(int argc,char**argv){
 assert(argc==3);
 ifstream p(argv[2]);
 int a,b,k,r; LL value;
 while(p>>a>>b>>k>>r>>value){
   assert(abs(value)<1000000000000LL);
   assert(k>=0&&k<(1<<19));
   if(a==-1)A=value;
   else if(a==-2)B=value;
   else if(a==-3)C=value;
   else if(a==0 && b==1 && r==0)price[k]=value;
   else if(a==6)extra[b]=value;
   else if(a==8)nine[b]=value;
   else if(a==-4)moment[b][k]=value;
   else {assert(a>=0&&a<=1&&b>=2&&b<=4&&k>=0&&k<=1);receive[a][b][k]=value;}
 }
 assert(p.eof()&&28*A-(2*M-224)*B+6*C>0&&B>=0&&C>=0);
 ifstream data(argv[1]);
 int prev=8;
 for(string line;getline(data,line);){
  istringstream in(line);
  in>>n;assert(n>=prev&&n<=9);prev=n;
  for(int i=0;i<n;i++)in>>g[i];
  int ignored;in>>heavy>>ignored>>forced;
  assert(in&&!(forced&~heavy));
  full=(1<<n)-1;
  for(int z=1;z<=full;z++)edges[z]=edges[z&(z-1)]+pc(g[__builtin_ctz(z)]&z);
  starts=0;
  for(int i=0;i<n;i++){
    int m=full^(1<<i);
    for(int a=m;a;a=(a-1)&m)
     if(edges[a]+edges[m^a]<=1){starts|=1<<i;break;}
  }
  explore(0,0);
 }
 for(int d:{8,9})cout<<d<<" "<<assignments[d]<<" "<<kept[d]<<" "<<maxscore[d-8]<<endl;
}
