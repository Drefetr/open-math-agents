#include <bits/stdc++.h>
using namespace std;
int bit(int i){return 1<<i;}
int lo(int m){return __builtin_ctz(m);}
int pc(int m){return __builtin_popcount(m);}
int A[13],H[13],D[13],T[286],n,steps,goal;
int stamp[8192],seen[8192],ok[8192],alpha[8192],id,serial;
vector<int> F;
int got;
vector<unsigned long long> witnesses;
ofstream cert;
void append(int used){
 int R[13]={};
 for(int p=used;p;p&=p-1){
   int i=lo(p),j=H[i];
   assert(A[i]&bit(j));
   R[i]|=bit(j);R[j]|=bit(i);
 }
 assert(serial<INT_MAX); ++serial;
 int bad=0;
 for(int i=0;i<13;i++)for(int j=0;j<i;j++)if(A[i]&bit(j)){
    if(R[i]&bit(j)){assert(!(R[i]&R[j]));continue;}
    assert(!(A[i]&A[j]&~(R[i]|R[j])));
    if(!(used&bit(i))||!(used&bit(j)))continue;
    int f=bit(i)|bit(j)|bit(H[i])|bit(H[j]);
    bool valid=true;
    for(int k=0;k<n;k++)if((T[k]&f)==T[k]){valid=false;break;}
    if(!valid)continue;
    assert(pc(f)==4);bad++;
    for(int p=8191^f;;p=(p-1)&~f){
        if(pc(p)<=5){
          int m=p|f;
          if(seen[m]!=serial){
            seen[m]=serial;
            if(abs(ok[m])!=id){
              ok[m]=id;
              for(int k=0;k<n;k++)if((T[k]&m)==T[k]){ok[m]=-id;break;}
              alpha[m]=0;
            }
            if(ok[m]==id){
               int v=++alpha[m];assert(v<=pc(m)-3);
               if(v==pc(m)-3)for(int s=m;s;s=(s-1)&m)if(pc(s)==4)stamp[s]=id;
            }
          }
        }
        if(!p)break;
    }
 }
 unsigned long long state=0;
 for(int i=0;i<13;i++)if(used&bit(i))state|=(unsigned long long)(H[i]+1)<<(4*i);
 witnesses.push_back(state);
 got=bad?got+1:goal;
}
#include "pack13.hpp"
// The packed clause weights are all one. Each orientation is verified
// before being charged to every triangle-free row that meets it.
int main(int argc,char** argv){
 assert(argc==2);
 cert.open(argv[1]);assert(cert);
 int m, count=0, first=0, second=0, third=0;
 while(cin>>m){
   ++count;
   n=0;
   for(int i=0;i<13;i++)assert(cin>>A[i]);
   for(int i=0;i<13;i++){
     assert(0<=A[i]&&A[i]<8192&&!(A[i]&bit(i)));
     for(int j=0;j<i;j++)assert(!!(A[i]&bit(j))==!!(A[j]&bit(i)));
   }
   for(int i=0;i<13;i++)for(int j=0;j<i;j++)if(A[i]&bit(j))
    for(int l=0;l<j;l++)if(A[i]&A[j]&bit(l))T[n++]=bit(i)|bit(j)|bit(l);
   assert(m>=29&&m<=32);
   goal=88-2*m;
   unsigned seed=39107;
   for(int r=0;r<3;r++){
      if(r)for(int i=n;i>1;i--){
         seed=1664525U*seed+1013904223U;
         swap(T[i-1],T[seed%i]);
      }
      assert(id<INT_MAX);id++;got=0;witnesses.clear();
      for(int b=1;b<=5&&got<goal;b++){
         steps=50000;search(0,0,b);
      }
      if(got==goal)break;
      if(r==0)first++;
      if(r==1)second++;
   }
   if(got==goal){
      cert<<witnesses.size();for(auto h:witnesses)cert<<" "<<h;cert<<"\n";
   }else{
      cert<<"0\n";
      third++;
      cout<<m;for(int i=0;i<13;i++)cout<<" "<<A[i];cout<<"\n";
   }
 }
 cert.close();assert(cert);
 cerr<<count<<" "<<first<<" "<<second<<" "<<third<<endl;
}
