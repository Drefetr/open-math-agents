// Adapted from ../../H39/StepSmall.cpp. Small-root bound at M≤129.
#include <bits/stdc++.h>
using namespace std;
int pc(int m){return __builtin_popcount((unsigned)m);}
int n,g[9],D[9],full,heavy,forced,edges[512],starts;
constexpr int M=129;
using LL=long long;
LL A,B,C;
LL price[1<<19],extra[1<<19];
LL receive[2][5][2],moment[5][2];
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
// A feasible forced loss may still fail one of the joint tests.
bool possible(int z,int v){
 int lost=n-edges[z];
 for(int a=z;a;a&=a-1)lost+=7+D[__builtin_ctz(a)];
 return lost<=M-67 && 28-pc(z)-(7+D[v]-pc(g[v]&z))>=11;
}
void check(int s){
 assert(n==8 || n==9);
 ++assignments[n];
 int code[9]={};
 for(int i=0;i<n;i++){
  for(int a=g[i];a;a&=a-1)code[i]+=1<<(4*D[__builtin_ctz(a)]);
  assert(code[i]<(1<<19));
 }
 LL upper=A-B*(n-8)+C*(2*edges[full]-3*n);
 for(int i=0;i<n;i++){
   int w=D[i],h=code[i];
   if(n==8 && w==1)upper+=price[h];
   if(n==9 && w==0)upper+=extra[h]-price[h];
   if(w>=2){
     upper-=receive[n-8][w][0];
     if(n==8)upper-=pc(g[i])*moment[w][0]+(h%16)*moment[w][1];
   }
 }
 if(upper<0){maxscore[n-8]=max(maxscore[n-8],upper);return;}
 int must=0;
 int trigger=starts;
 for(int i=0;i<n;i++)if(!survives(i,0))trigger|=1<<i;
 int loss[9];
 for(int i=0;i<n;i++)loss[i]=closeZ(1<<i);
 // A retained j of start i would force ten edges in its exterior link
 // when all of its link neighbours are already lost in i.
 bool updating=true;
 while(updating){
   updating=false;
   for(int a=trigger;a;a&=a-1){
     int i=__builtin_ctz(a),z=loss[i];
     for(int b=trigger&~z;b;b&=b-1){
       int j=__builtin_ctz(b),u=loss[j];
       if(pc(u)<5||pc(z&g[j])!=pc(g[j]))continue;
       int rem=M-n+edges[u];
       for(int t=u;t;t&=t-1)rem-=7+D[__builtin_ctz(t)];
       if(rem<73){loss[i]=closeZ(z|(1<<j));updating=true;break;}
     }
   }
 }
 // Full closure for all eight starts is impossible.
 if(n==8){
    int j=0;for(int v=0;v<8;v++)j+=loss[v]==full;
    if(j==8)return;
 }
 for(int v=0;v<n;v++){
    if(!(trigger>>v&1))continue;
    int z=loss[v];
    if(!possible(z,v))return;
    for(int a=full^z;a;a&=a-1)
       if(!possible(closeZ(z|(a&-a)),v))must|=a&-a;
 }
 // The common remainder of the starts that close the entire link.
 int complete=0;
 for(int i=0;i<n;i++)if((trigger>>i&1)&&loss[i]==full)complete|=1<<i;
 if(complete){
    int E=M-8*n-s+edges[full];
    int budget=E-67;
    assert(budget>=0);
    if(budget<=2){
       int c=pc(complete),r=edges[complete]?5:4;
       int cap=99;
       for(int a=complete;a;a&=a-1){
          int v=__builtin_ctz(a);
          cap=min(cap,7+D[v]-pc(g[v]));
       }
       if(12-c<r)cap=0;
       int deficit=8*(28-n)-2*E;
       if(deficit-6*budget>cap*(8-r))return;
    }
 }
 ++kept[n];
 // Subtract demands and supplies assumed prematurely.
 LL score=upper;
 for(int i=0;i<n;i++){
   int w=D[i],h=code[i];
   if(must>>i&1){
      if(n==8&&w==1)score-=extra[h];
      if(w>=2)score-=receive[n-8][w][1];
   }
   if(n==9&&w==0&&((starts>>i&1)||!survives(i,full^g[i])))score-=extra[h];
 }
 assert(score<0);
 maxscore[n-8]=max(maxscore[n-8],score);
}
void explore(int i,int s){
 if(s>19)return;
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
   assert(abs(value)<10000000LL);
   assert(k>=0&&k<(1<<19));
   if(a==-1)A=value;
   else if(a==-2)B=value;
   else if(a==-3)C=value;
   else if(a==0 && b==1 && r==0)price[k]=value;
   else if(a==6)extra[b]=value;
   else if(a==-4)moment[b][k]=value;
   else {assert(a>=0&&a<=1&&b>=2&&b<=4&&k>=0&&k<=1);receive[a][b][k]=value;}
 }
 assert(p.eof()&&29*A-(2*M-232)*B>0&&B>=0&&C>=0);

 ifstream data(argv[1]);
 int prev=8,lines=0;
 for(string line;getline(data,line);){
  ++lines;
  istringstream in(line);
  in>>n;assert(n>=prev&&n<=9);prev=n;
  for(int i=0;i<n;i++)in>>g[i];
  int ignored;in>>heavy>>ignored>>forced;
  assert(in&&!(forced&~heavy));
  full=(1<<n)-1;
  int p,k;in>>k;bool no=false;
  while(k--){
    in>>p; int lost=full&~(heavy|p);
    if(pc(lost)>2)no=true;
    if(pc(lost)==2){
       int a=__builtin_ctz(lost);
       if(n!=8 || !(g[a]&lost))no=true;
       for(int j=0;j<n;j++)if(!(p>>j&1)&&!(lost>>j&1)&&(g[j]&lost))forced|=1<<j;
    }
    if(pc(lost)==1)forced|=g[__builtin_ctz(lost)]&heavy&~p;
  }
  assert(in);
  if(no||(forced&~heavy))continue;
  for(int z=1;z<=full;z++)edges[z]=edges[z&(z-1)]+pc(g[__builtin_ctz(z)]&z);
  if(n==8)assert(edges[full]-pc(heavy)-pc(forced)<=6);
  starts=0;
  for(int i=0;i<n;i++){
    int m=full^(1<<i);
    for(int a=m;a;a=(a-1)&m)
     if(edges[a]+edges[m^a]<=1){starts|=1<<i;break;}
  }
  explore(0,0);
 }
 assert(lines==6591);
 for(int d:{8,9})cout<<d<<" "<<assignments[d]<<" "<<kept[d]<<" "<<maxscore[d-8]<<endl;
}
