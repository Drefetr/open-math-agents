#include "peel.hpp"
int main(int argc,char **argv){
 assert(argc==3);
 int e;G a{};
 while(cin>>e){
   assert(e==36||e==35);
   for(int i=0;i<12;i++)assert(cin>>a[i]);
   bool ok=false;
   G p{};iota(p.begin(),p.end(),0);
   mt19937 gen(67);
   for(int k=0;k<atoi(argv[1]);k++){
     G b{};
     for(int i=0;i<12;i++)for(int j=0;j<12;j++)
       if(a[p[i]]&bit(p[j]))b[i]|=bit(j);
     Screen s{};s.budget=atoi(argv[2]);
     if(s.run(b.data())){ok=true;break;}
     for(int i=11;i>0;i--)swap(p[i],p[gen()%(i+1)]);
   }
   if(!ok){cout<<e;for(int i=0;i<12;i++)cout<<" "<<a[i];cout<<"\n";}
 }
}
