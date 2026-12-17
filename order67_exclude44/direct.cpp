#include "peel.hpp"
int main(){
 ll t;int y,x,i,m;
 while(cin>>t>>y>>x>>i>>m){
   auto a=graph(t);
   auto put=[&](int j,int M){
      a[j]=M;
      for(int k=0;k<13;k++)a[k]=(a[k]&~bit(j))|((M>>k&1)<<j);
   };
   put(11,y);put(12,x);put(i,m^bit(i));
   Screen s{};s.budget=100000;
   if(!s.run(a.data()))cout<<i<<" "<<m<<"\n";
 }
}
