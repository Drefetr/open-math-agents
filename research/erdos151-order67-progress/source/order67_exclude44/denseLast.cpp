#include "peel.hpp"
int roots[4096][12],owners[4096];
bool rooted(int,int,int,int);
#define ROOT_STAGE
#include "denseFinal.cpp"
bool rooted(int m,int i,int j,int k){
 if(!(roots[m][i]&bit(w[i])))return false;
 int u=owners[m];
 if(!j)u&=~2;
 if(!k)u&=~4;
 return u!=0;
}
int main(int argc,char **argv){
 assert(argc==3);
 ifstream f("../order67_exclude45/residual11_exc.txt");ll t;string q;
 while(f>>q>>t)base.insert(signature(graph(t),11));
 assert(base.size()>100);
 Weights::load(argv[1]);
 ifstream g(argv[2]);
 int e,cap;
 while(cin>>e>>cap){
   for(int i=0;i<12;i++){int v;assert(cin>>a[i]);assert(g>>v);assert(a[i]==v);}
   memset(roots,0,sizeof roots);
   for(int m;;){
     assert(g>>m);if(!m)break;
     int i;assert(g>>i);assert(g>>roots[m][i]>>owners[m]);
   }
   if(finish(e,cap)){cout<<e<<" "<<cap;for(int i=0;i<12;i++)cout<<" "<<a[i];cout<<endl;}
 }
 assert(!(g>>e));
}
