#include <bits/stdc++.h>
using namespace std;
int bit(int i){return 1<<i;}
int lo(int m){return __builtin_ctz(m);}
int pc(int m){return __builtin_popcount(m);}
int A[12],H[12],D[12],T[220],n,steps,goal;
int stamp[4096],seen[4096],ok[4096],alpha[4096],id,serial;
vector<int> F;
int got;
vector<unsigned long long> witnesses;
ofstream cert;
void append(int used){
 int R[12]={};
 for(int p=used;p;p&=p-1){
   int i=lo(p),j=H[i];
   assert(A[i]&bit(j));
   R[i]|=bit(j);R[j]|=bit(i);
 }
 assert(serial<INT_MAX); ++serial;
 int bad=0;
 for(int i=0;i<12;i++)for(int j=0;j<i;j++)if(A[i]&bit(j)){
    if(R[i]&bit(j)){assert(!(R[i]&R[j]));continue;}
    assert(!(A[i]&A[j]&~(R[i]|R[j])));
    if(!(used&bit(i))||!(used&bit(j)))continue;
    int f=bit(i)|bit(j)|bit(H[i])|bit(H[j]);
    bool valid=true;
    for(int k=0;k<n;k++)if((T[k]&f)==T[k]){valid=false;break;}
    if(!valid)continue;
    assert(pc(f)==4);bad++;
    for(int p=4095^f;;p=(p-1)&~f){
#ifdef ELEVEN_SIDE
        if(pc(p)<=5){
#else
        if(pc(p)<=3){
#endif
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
 for(int i=0;i<12;i++)if(used&bit(i))state|=(unsigned long long)(H[i]+1)<<(4*i);
 witnesses.push_back(state);
 got=bad?got+1:goal;
}
#ifdef FASTPACK
#include "fastPack.hpp"
#else
void search(int s,int used,int bound){
 if(--steps<0)return;
 while(s<n){
   int p=T[s],i=lo(p),j=lo(p&(p-1));
   if(!((D[i]|D[j])&p))break;
   ++s;
 }
 if(s==n){append(used);return;}
 for(int p=T[s]&~used;p;p&=p-1){
   int i=lo(p);
   for(int q=T[s]^bit(i);q;q&=q-1){
     int j=lo(q);if(D[i]&D[j])continue;
     int saved=F.size();bool good=true;
     for(int t=used&A[i]&~(A[j]|bit(j));t;t&=t-1){
       int k=lo(t),h=H[k];
       if((A[i]|bit(i))&bit(h))continue;
       int f=bit(i)|bit(k)|bit(j)|bit(h);
       if(stamp[f]==id||int(F.size())>=bound){good=false;break;}
       F.push_back(f);
     }
     if(good){
       H[i]=j;D[i]|=bit(j);D[j]|=bit(i);
       int was=got;
       search(s+1,used|bit(i),bound);
       D[i]^=bit(j);D[j]^=bit(i);
       F.resize(saved);
       if(steps<0||got==goal)return;
       if(was!=got)for(int f:F)if(stamp[f]==id)return;
     }else F.resize(saved);
   }
 }
}
#endif
// The packed clause weights are all one. Each orientation is verified
// before being charged to every triangle-free row that meets it.
int main(int argc,char** argv){
 assert(argc==2);
 cert.open(argv[1]);assert(cert);
 int m, count=0, first=0, second=0, third=0;
 while(cin>>m){
   ++count;
   n=0;
   for(int i=0;i<12;i++)assert(cin>>A[i]);
   for(int i=0;i<12;i++){
     assert(0<=A[i]&&A[i]<4096&&!(A[i]&bit(i)));
     for(int j=0;j<i;j++)assert(!!(A[i]&bit(j))==!!(A[j]&bit(i)));
   }
   for(int i=0;i<12;i++)for(int j=0;j<i;j++)if(A[i]&bit(j))
    for(int l=0;l<j;l++)if(A[i]&A[j]&bit(l))T[n++]=bit(i)|bit(j)|bit(l);
#ifdef ELEVEN_SIDE
    // Projecting the eleven rows onto a residual with one removable
    // vertex deleted gives eleven positions padded at vertex 11.
#ifdef INDEPENDENT_NINE
    goal=(A[11] ? 79 : 75)-2*m;
#else
    goal=(A[11] ? 76 : 67)-2*m;
#endif
    assert(1<=goal&&goal<=30);
#elif defined(ROW_GOAL)
    static_assert(1<=ROW_GOAL && ROW_GOAL<31);
    assert(m==RESIDUAL_EDGES);
    goal=ROW_GOAL;
#elif defined(HEAVY35)
   assert(m==35);
   goal=13;
#elif defined(NEAR35)
   assert(m==35);
   goal=19;
#else
   goal=10;
#endif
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
      cout<<m;for(int i=0;i<12;i++)cout<<" "<<A[i];cout<<"\n";
   }
 }
 cert.close();assert(cert);
 cerr<<count<<" "<<first<<" "<<second<<" "<<third<<endl;
}
