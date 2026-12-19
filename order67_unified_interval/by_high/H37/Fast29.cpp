#include <bits/stdc++.h>
using namespace std;
using ll=long long;
int pc(int s){return __builtin_popcount(s);}
int d,F,g[12],cost[4096],M;
ll A,B,C,heavy[5],pairScore[5][100][10];
long long checks[13],maximum[13],bad[13];
int strongMemo[4096];
bool strong(int s){
 if(pc(s)<8)return false;
 if(strongMemo[s])return strongMemo[s]>0;
 for(int z=s;z;z=(z-1)&s)if(cost[z]+cost[s^z]<=1){strongMemo[s]=-1;return false;}
 strongMemo[s]=1;return true;
}
void readPrices(char* name){
 ifstream file(name);assert(file);
 int a,b,c,k;ll w;set<array<int,4>>seen;
 while(file>>a>>b>>c>>k>>w){
   assert(abs(w)<1000000000000ll&&0<=k&&k<=9);
   assert(seen.insert({a,b,c,k}).second);
   if(a<0){
     if(a==-1)A=w;
     else if(a==-2)B=w;
     else{assert(a==-3);C=w;}
   }else if(a==1&&b>=2){
     assert(b<=4&&c==0&&k==0&&w<=0);
     heavy[b]=-w;
   }else if(k==0){
     assert(a==0&&1<=b&&b<=4&&0<=c&&c<100);
     for(int j=0;j<10;j++)pairScore[b][c][j]-=w;
   }else{
     assert(b==0&&1<=a&&a<=4&&0<=c&&c<100&&w>=0);
     for(int j=k;j<10;j++)pairScore[a][c][j]+=w;
   }
 }
 assert(file.eof()&&B>=0&&C>=0);
 ll lower=29*A-(2*M-232)*B;
 cerr<<"lower "<<lower<<" A B C "<<A<<" "<<B<<" "<<C<<"\n";
 assert(lower>0);
}
void checkSmall(){
 int x;
 while(cin>>d){
   assert(d==8||d==9);
   ll score=A-B*(d-8)-3*d*C;
   for(int i=0;i<d;i++){
     cin>>x;int b=(x/100)>>20,c=(x/100)&1048575,p=0;
     for(int t=c;t;t>>=4)p+=t&15;
     int code=p+16*(c&15);
     score+=C*p;
     if(d==8&&b)score-=pairScore[b][code][x%10];
     if(d==9&&b==0)score+=pairScore[1][code][x/10%10];
     if(d==9&&b>=2)score-=heavy[b];
   }
   checks[d]++;maximum[d]=max(maximum[d],score);
   if(score>0)bad[d]++;
 }
}
int supply(int i,int L){
 int full=F^(1<<i);int p=pc(g[i]),forced=L&g[i];
 int result=0;
 if(p<=3){
   for(int b=g[i];;b=(b-1)&g[i]){
     result+=strong(full&~(forced|b));if(!b)break;
   }
   if(result==(1<<p))result++;
 }else if(strong(full&~forced)){
   result=1;
   for(int b=g[i];b;b&=b-1)result+=strong(full&~(forced|(b&-b)));
 }
 return result;
}
int reach[4096],room[4096];
int allow[32];
void prepare(int lim){
 fill(allow,allow+32,0);
 for(int z=1;z<=F;z++){
    int r=z&(z-1),first=__builtin_ctz(z);
    reach[z]=reach[r]|g[first];
    cost[z]=cost[r]+pc(g[first]&z);
    strongMemo[z]=0;
 }
 for(int u=0;u<=F;u++){
    int z=F^u,q=pc(u),cut=cost[F]-cost[u]-cost[z];
    int top=min(lim-cut,M-65-d-7*pc(z)+cost[z]+q);
    if(top>=q)for(int a=u;a;a&=a-1){
      int c=pc(g[__builtin_ctz(a)]&z);
      if(c>3){top=-1;break;}
      if(d==11){cut+=max(0,c-1);top=min(top,lim-cut);}
    }
    room[u]=top;
    for(int h=q;h<=top;h++)allow[h]|=z;
 }
}
bool startsPossible(int L,int lim){
 int H=F^L,q=pc(H),t=0;
 for(int i=0;i<d;i++){
   int z=1<<i,old;
   do{
    old=z;z|=reach[z]&L;
   }while(old!=z&&pc(z)<=d-8);
   if(!strong(F^z)){
     if(!(allow[q]>>i&1))return false;
     t|=1<<i;
   }
 }
 if(!t)return true;
 for(int u=H;;u=(u-1)&H){
   if(room[u]>=q)t&=u;
   if(!t||!u)break;
 }
 return !t;
}
void checkLarge(){
 string line;
 while(getline(cin,line)){
   istringstream row(line); d=0;int j;
   while(row>>j){assert(d<12);g[d++]=j;}
   if(d<10)continue;
   int lim=d==12?10:(d==11?20:18);
   F=(1<<d)-1; int may=0,twice=0,sum=0;
   for(int i=0;i<d;i++){
     int p=pc(g[i]);sum+=p;
     if(p<=4)may|=1<<i;
     if(p>=6)twice++;
   }
   if(d-pc(may)+twice>lim)continue;
   prepare(lim);
   for(int L=may;;L=(L-1)&may){
     int q=d-pc(L);
     if(q+twice>lim){if(!L)break;continue;}
     if(!startsPossible(L,lim)){if(!L)break;continue;}
     ll base=A-B*(d-8)+C*(sum-3*d)+q*heavy[d-8];
     ll score=base;
     int code[12];
     for(int b=L;b;b&=b-1){
       int i=__builtin_ctz(b),p=pc(g[i]);
       code[i]=p+16*pc(g[i]&L);
       score+=pairScore[d-8][code[i]][p<=3?(1<<p)+1:p+1];
     }
     if(score>0){
        score=base;
        for(int b=L;b;b&=b-1){
          int i=__builtin_ctz(b);
          score+=pairScore[d-8][code[i]][supply(i,L)];
        }

     }
     checks[d]++;maximum[d]=max(maximum[d],score);
     if(score>0){
       bad[d]++;
       cout<<d<<" ";
       for(int i=0;i<d;i++){
        int p=pc(g[i]),l=pc(g[i]&L);
        cout<<((L>>i&1)?(l+16*(p-l))*100+10*supply(i,L):((1<<20)+p)*100)<<" ";
       }
       cout<<"\n";
     }
     if(!L)break;
   }
 }
}
int main(int argc,char**argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 M=stoi(argv[1]);readPrices(argv[2]);
 fill(maximum,maximum+13,LLONG_MIN);
 bool large=argc>3;
 if(large)checkLarge();else checkSmall();
 for(int d=large?10:8;d<=(large?12:9);d++)cerr<<d<<" tested "<<checks[d]<<" max "<<maximum[d]<<" bad "<<bad[d]<<"\n";
 for(int d=large?10:8;d<=(large?12:9);d++)assert(checks[d]&&!bad[d]);
}
