#include "peel.hpp"
int main(){
 int e; G a{};
 while(cin>>e){
   assert(e==37);
   for(int i=0;i<12;i++)assert(cin>>a[i]);
   Screen s{};s.budget=15000;
   if(s.run(a.data()))continue;
   cout<<e;for(int i=0;i<12;i++)cout<<" "<<a[i];cout<<"\n";
 }
}
