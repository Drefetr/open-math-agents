// Small-root discharging. Uses the order-independent seeds of Round 3.
#include <bits/stdc++.h>
using namespace std;
int pc(int m){return __builtin_popcount((unsigned)m);}
int n,g[9],D[9],full,heavy,forced,edges[512],starts;
int M,need,bfrac;
unsigned char offer[1<<19];
using Key=array<int,11>;
map<Key,int> least;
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
bool possible(int z,int v){
 int lost=n-edges[z];
 for(int a=z;a;a&=a-1)lost+=7+D[__builtin_ctz(a)];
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
 for(int v=0;v<n;v++){
   if(!(starts>>v&1)&&survives(v,0))continue;
   int z=closeZ(1<<v);
   if(!possible(z,v))return;
   if(z==full){
    if(7+D[v]-pc(g[v])<4)return;
    ++closed;
   }
   for(int a=full^z;a;a&=a-1)
    if(!possible(closeZ(z|(a&-a)),v))must|=a&-a;
 }
 int rest=M-8*n+edges[full]-s;
 if(n==8 && closed==8 && rest<=68)return;
 if(closed>=n-1 && rest==65)return;
 ++kept[n];
 Key key={n};int r=0,y=(28*(n-8)-need)*277200;
 for(int i=0;i<n;i++){
   int w=D[i],h=code[i],m=0;
   if(n==8 && w==1){
    unsigned char quality=(must>>i&1)?1:2;
    offer[h]=max(offer[h],quality);
   }
   if(w==9-n)key[++r]=h;
   for(int t=h>>8;t;t>>=4)m+=t&15;
   if(w>=2)y+=(28*w-need)*(bfrac*27720/(8+w-m)+(n==8?(10-bfrac)*27720/8:0));
 }
 sort(key.begin()+1,key.end());
 auto [it,fresh]=least.emplace(key,y);
 if(!fresh)it->second=min(it->second,y);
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
 assert(argc==4);
 M=stoi(argv[2]); need=2*M-224; bfrac=stoi(argv[3]);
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
 for(int d:{8,9})cerr<<d<<" trials "<<assignments[d]<<" passing "<<kept[d]<<endl;
 for(auto [key,y]:least){for(int x:key)cout<<x<<" ";cout<<y<<"\n";}
}
