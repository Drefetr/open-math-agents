// Small-root discharging. Uses the order-independent seeds of Round 3.
#include <bits/stdc++.h>
using namespace std;
int pc(int m){return __builtin_popcount((unsigned)m);}
int n,g[9],D[9],full,heavy,forced,edges[512],starts;
constexpr int M=WITNESS;
static_assert(M==124||M==125);
using LL=long long;
LL A,B,C;
LL price[1<<19],extra[1<<19];
LL receive[2][5][2],moment[5][4],nine[1<<19];
LL maxscore[2]={LLONG_MIN,LLONG_MIN};
unsigned char offer[1<<19];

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
 if(M==125 && lost>M-75 && pc(z)>=4){
   int bound=2+pc(g[v]&~z);
   if(survive[v]){
    int k=pc(g[v]&z&~survive[v]);
    bound=max(bound,k==0?10:k==1?6:2);
    if(!(g[v]&~survive[v]))bound=max(bound,10+pc(g[v]&~z));
   }
   if(M-lost<62+bound)return false;
 }
 return lost<=M-65 && 27-pc(z)-(7+D[v]-pc(g[v]&z))>=11;
}
void check(int s){
 ++assignments[n];
 int code[9]={};
 for(int i=0;i<n;i++){
  for(int a=g[i];a;a&=a-1)code[i]+=1<<(4*D[__builtin_ctz(a)]);
  if(n==9&&!D[i]){
   assert(code[i]<(1<<19));
   if(!offer[code[i]])return;
   if(offer[code[i]]==1 && ((starts>>i&1)||!survives(i,full^g[i])))return;
  }
 }
 int must=0,closed=0;
 fill(begin(survive),end(survive),0);
 bool change=true;
 while(change){
   change=false; closed=0;
   for(int v=0;v<n;v++){
     if(!(starts>>v&1)&&survives(v,0))continue;
     int z=closeZ(1<<v);
     if(!possible(z,v))return;
     if(z==full){
       if(7+D[v]-pc(g[v])<4)return;
       ++closed;
     }
     for(int a=full^z;a;a&=a-1){
       if(possible(closeZ(z|(a&-a)),v))continue;
       must|=a&-a;
       int j=__builtin_ctz(a);
       if(M==125 && (!survive[j]||pc(g[j]&survive[j])<pc(g[j]&z))){
         survive[j]=z;change=true;
       }
     }
   }
 }
 int rest=M-8*n+edges[full]-s;
 if(n==8 && closed==8 && rest<=68)return;
 if(closed>=n-1 && rest==65)return;
 ++kept[n];
 // Direct scores before any sorting or coalescing.
 LL score=A-(n-8)*B+(2*edges[full]-3*n)*C;
 for(int i=0;i<n;i++){
   int w=D[i],h=code[i];
   bool demand=(must>>i)&1;
   if(n==8 && w==1){
     unsigned char quality=demand?1:2;
     offer[h]=max(offer[h],quality);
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
       score-=p*moment[w][1]+(h%16)*moment[w][2]+(p==2&&demand)*moment[w][3];
     }
     score-=receive[n-8][w][0];
     if(demand)score-=receive[n-8][w][1];
   }
 }
 maxscore[n-8]=max(maxscore[n-8],score);
 assert(score<0);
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
   else if(a==1 && b==0 && r==1)extra[k]=value;
   else if(a==1 && b==1 && r==1)nine[k]=value;
   else if(a==0 && b>=2 && k>0)moment[b][k]=value;
   else {assert(a>=0&&a<=1&&b>=2&&b<=4&&k==0&&r>=0&&r<=1);receive[a][b][r]=value;}
 }
 assert(p.eof()&&28*A-(2*M-224)*B+6*(M-124)*C>0&&B>=0&&C>=0);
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
