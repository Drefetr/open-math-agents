#include <bits/stdc++.h>
using namespace std;
int pc(int x){return __builtin_popcount(x);}
int cost[4096],g[12];
int main(int argc,char**argv){
 for(int n=10;n<=12;n++){
   int F=(1<<n)-1,total=0;int cap=n==12?8:n==11?16:17;
   int seen=0;
   int maxL=0;set<pair<int,int>> out;
   ifstream data("c"+to_string(n));
   while(data>>g[0]){
      ++seen;
      for(int j=1;j<n;j++)data>>g[j];
      int possible=0,must=0;
      for(int j=0;j<n;j++)if(pc(g[j])<=4)possible+=1<<j;else if(pc(g[j])>5)must+=1<<j;
      if(pc(possible)<9 || n-pc(possible)+pc(must)>cap)continue;
      for(int s=1;s<=F;s++)cost[s]=cost[s&(s-1)]+pc(g[__builtin_ctz(s)]&s);
      for(int L=possible;L;L=(L-1)&possible){
       int l=pc(L),H=F^L,q=n-l;
       if(l<9||q+pc(must)>cap)continue;
       int t=0;
       for(int j=0;j<n;j++){
        int z=1<<j,old;
        do{
          old=z;
          for(int a=L&~z;a;a&=a-1)if(g[__builtin_ctz(a)]&z)z|=a&-a;
        }while(old!=z&&pc(z)<=n-8);
        if(pc(z)>n-8)t|=1<<j;
       }
       if(t)for(int u=H;;u=(u-1)&H){
        int z=F^u;
        if(n+7*pc(z)+pc(H&z)+pc(must&z)-cost[z]<=58){
         int w=q+pc(must&z);
         for(int a=u;a;a&=a-1){
          int i=__builtin_ctz(a),c=pc(g[i]&z);
          if(c>3){w=30;break;}
          w+=max(c,(must>>i)&1)+(n==11?max(0,c-1):0);
         }
         if(w<=cap)t&=u;
        }
        if(!t||!u)break;
       }
       if(!t){
         maxL=max(maxL,l);total++;
         out.emplace(l,cost[F]);
       }
      }
   }
   assert(seen==(n==10?882:n==11?14002:278316));assert(total==0);
   cerr<<n<<" "<<maxL<<" "<<total<<" ";for(auto [l,t]:out)cerr<<l<<":"<<t<<" ";cerr<<endl;
 }
}
