// One row can meet at most |M|-3 of the demands. Check each
// disjunct using the original graph and a new list of red edges.
#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
 assert(argc==2);
 ifstream witness(argv[1]);assert(witness);
 int forced;
 while(cin>>forced){
    int a[13],d=0;
    for(int& m:a){assert(cin>>m);assert(0<=m&&m<8192);d+=__builtin_popcount(m);}
    const int width=9,goal=88-2*forced;
    assert(forced>=29&&forced<=32&&d==2*forced);
    vector<int> triangles;
    for(int i=0;i<13;i++){
       assert(!(a[i]>>i&1));
       for(int j=0;j<i;j++){
          assert((a[i]>>j&1)==(a[j]>>i&1));
          if(a[i]>>j&1)for(int k=0;k<j;k++)if(a[i]&a[j]&(1<<k))
             triangles.push_back((1<<i)|(1<<j)|(1<<k));
       }
    }
    int n;assert(witness>>n&&n>=0&&n<=goal);
    if(!n){
       cout<<forced;for(int m:a)cout<<" "<<m;cout<<"\n";
       continue;
    }
    unsigned int clause[8192]={};
    bool direct=false;
    for(int r=0;r<n;r++){
       unsigned long long state;assert(witness>>state);
       int head[13];bool red[13][13]={};
       for(int i=0;i<13;i++){
          int j=head[i]=int(state&15)-1;state>>=4;
          if(j<0)continue;
          assert(j<13&&(a[i]>>j&1));
          red[i][j]=red[j][i]=true;
       }
       assert(!state);
       for(int tri:triangles){
          int k=__builtin_ctz(tri),i=31-__builtin_clz(tri);
          int j=__builtin_ctz(tri^(1<<i)^(1<<k));
          int t=red[i][j]+red[i][k]+red[j][k];assert(t==1||t==2);
       }
       bool conflict=false;
       for(int i=0;i<13;i++)if(head[i]>=0)
       for(int j=0;j<i;j++)if(head[j]>=0&&(a[i]>>j&1)&&!red[i][j]){
          int f=(1<<i)|(1<<j)|(1<<head[i])|(1<<head[j]);
          bool safe=true;
          for(int t:triangles)if((t&f)==t){safe=false;break;}
          if(safe){assert(__builtin_popcount(f)==4);clause[f]|=1<<r;conflict=true;}
       }
       if(!conflict)direct=true;
    }
    if(direct)continue;
    assert(n==goal);
    // In increasing mask order propagate unions from immediate subsets.
    // An invalid subset containing a triangle makes every superset invalid.
    for(int t:triangles)clause[t]=(1<<goal);
    for(int m=1;m<8192;m++){
       int k=__builtin_popcount(m);
       if(k<4||k>width)continue;
       for(int p=m;p;p&=p-1)clause[m]|=clause[m^(p&-p)];
       if(!(clause[m]&(1<<goal)))assert(__builtin_popcount(clause[m])<=k-3);
    }
 }
 assert(cin.eof());string extra;assert(!(witness>>extra));
}
