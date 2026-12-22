#include <bits/stdc++.h>
using namespace std;
int pc(int z){return __builtin_popcount(z);}
int M,n,F,g[12],cost[4096],D[12],P[12],L[12],H,big,starts;
using Row=array<int,13>;
set<Row> out;
int gone(int Z){
 int old;
 do{
   old=Z;
   for(int i=0;i<n;i++)if(pc(g[i]&Z)>=D[i])Z|=1<<i;
 }while(old!=Z);
 return Z;
}
bool strong(int m){
 if(pc(m)<8)return false;
 for(int s=m;s;s=(s-1)&m)if(cost[s]+cost[m^s]<=1)return false;
 return true;
}
bool pass(int C,int B){
 if(!C)return true;
 if(B<0)return false;
 assert(B<=2);
 int low=cost[C]?5:4,c=pc(C);
 for(int k=0;k<=B;k++){
   // At least k edges lost by the k deletions.
   int deficit=max(0,8*(19-k)-2*(65+B-k)),num=(deficit+7-low)/(8-low);
   int debit=max(0,num*(c-8+low));
   if(num&&low+c>12)continue;
   int misses=0;
   for(int t=C;t;t&=t-1){
     int v=__builtin_ctz(t),X=7+D[v]-P[v],A=0;
     for(int u=g[v];u;u&=u-1)A+=D[__builtin_ctz(u)];
     if(A+debit>17)misses=100;
     misses+=max(0,k+max(4,num)-X);
   }
   if(misses<=B)return true;
 }
 return false;
}
void light(int s){
 int B=M-65-64-s+cost[F],Z[8],closed=0;
 for(int v=0;v<8;v++){
   Z[v]=gone(1<<v);
   if(Z[v]==F)closed|=1<<v;
 }
 if(!pass(closed,B))return;
 int demand[8]={},extra=0,must=0;
 for(int v=0;v<8;v++){
   auto ok=[&](int z){
     if(z==F)return pass(closed|(1<<v),B);
     int lost=8-cost[z];
     for(int a=z;a;a&=a-1)lost+=7+D[__builtin_ctz(a)];
     return M-lost>=65;
   };
   if(!ok(Z[v]))return;
   for(int b=F^Z[v];b;b&=b-1)if(!ok(gone(Z[v]|(b&-b)))){
      int j=__builtin_ctz(b),loss=Z[v]&g[j];must|=1<<j;
      if(P[j]<=3){
         int id=0;
         for(int r=g[j];;r=(r-1)&g[j]){
           if(!(r&~loss))demand[j]|=1<<id;
           id++;
           if(!r)break;
         }
         if(loss==g[j]&&(loss>>v&1))extra|=1<<j;
      }else demand[j]|=loss;
   }
 }
 Row row{};row[0]=8;
 for(int j=0;j<8;j++){
   int t=pc(demand[j])+((P[j]<=3?extra:must)>>j&1);
   // At most D[j]-1 common positions can disappear if j survives.
   int maxSup=0,p=P[j];
   if(p<=3){
     for(int m=0;m<(1<<p);m++)maxSup+=pc(m)<D[j];
     if(p<D[j])maxSup++;
   }else maxSup=(D[j]>=1)+(D[j]>=2)*p;
   if(t>maxSup)return;
   row[j+1]=((D[j]<<20)+16*(P[j]-L[j])+L[j])*100+t;
 }
 sort(row.begin()+1,row.begin()+9);
 out.insert(row);
}
void nine(int s){
 // Lost positions in a nine-link must be tested only if x must disappear.
 for(int b=starts;b;b&=b-1){
   int z=gone(b&-b),lost=9-cost[z];
   for(int a=z;a;a&=a-1)lost+=7+D[__builtin_ctz(a)];
   if(M-lost<65)return;
 }
 Row row{};row[0]=9;
 for(int j=0;j<9;j++){
   int sup=D[j]==0&&L[j]==0&&strong(F^(1<<j));
   row[j+1]=((D[j]<<20)+16*(P[j]-L[j])+L[j])*100+10*sup;
 }
 sort(row.begin()+1,row.begin()+10);
 out.insert(row);
}
void assign(int i,int s){
 if(s>17)return;
 if(i==n){if(n==8)light(s);else nine(s);return;}
 int z=(H>>i&1)+(big>>i&1);
 for(D[i]=z;D[i]<=(z==2?4:z);D[i]++)assign(i+1,s+D[i]);
}
int main(int argc,char**argv){
 M=stoi(argv[1]);string line;
 while(getline(cin,line)){
  istringstream t(line);t>>n;
  if(n!=stoi(argv[2]))continue;
  F=(1<<n)-1;
  for(int i=0;i<n;i++)t>>g[i];
  int ignored,forced;t>>H>>ignored>>forced;
  for(int a=1;a<=F;a++)cost[a]=cost[a&(a-1)]+pc(g[__builtin_ctz(a)]&a);
  starts=0;
  for(int i=0;i<n;i++){
   P[i]=pc(g[i]);L[i]=pc(g[i]&~H);
   if(L[i]||!strong(F^(1<<i)))starts|=1<<i;
  }
  for(big=H;;big=(big-1)&H){if(!(forced&~big))assign(0,0);if(!big)break;}
 }
 cerr<<argv[2]<<" profiles "<<out.size()<<endl;
 for(auto &r:out){for(int i=0;i<=r[0];i++)cout<<r[i]<<" ";cout<<"\n";}
}
