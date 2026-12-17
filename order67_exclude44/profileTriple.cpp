#define DENSE_FINAL
#include "denseWeights.cpp"
int main(int argc,char **argv){
 assert(argc==2);load(argv[1]);e=36;
 auto profiles=domain[e];domain[e].clear();
 while(cin>>forced){
   for(int i=0;i<12;i++)assert(cin>>a[i]);
   stats[36][2]=0;check();if(stats[36][2]==0){cout<<"-\n";continue;}
   string out;
   for(auto [c,x,y,z,j,k]:profiles){
     setLimit38(j+2*k,c);
     int d=0,u=0;
     for(int i=0;i<12;i++){
        w[i]=lo(allow[i]);d+=w[i]==2;u+=w[i];
     }
     group[0]=x;group[1]=y;group[2]=z;
     out+=d<=z&&u<=y+2*z&&rec(12,j,k)?'1':'0';
   }
   cout<<out<<"\n";
 }
}
