#include <bits/stdc++.h>
using namespace std;
int A[12],H[12],D[12],T[220],n;
int bit(int i){return 1<<i;}
set<vector<int>> clauses;
void search(int s,int used){
 while(s<n){
   int p=T[s],i=__builtin_ctz(p),j=__builtin_ctz(p&(p-1));
   if(!((D[i]|D[j])&p))break;
   ++s;
 }
 if(s==n){
   int R[12]={};
   for(int i=0;i<12;i++)if(used&bit(i)){
     assert(A[i]&bit(H[i]));
     R[i]|=bit(H[i]);R[H[i]]|=bit(i);
   }
   set<int> bad;
   for(int i=0;i<12;i++)for(int j=0;j<i;j++)if(A[i]&bit(j)){
     if(R[i]&bit(j)){assert(!(R[i]&R[j]));continue;}
     assert(!(A[i]&A[j]&~(R[i]|R[j])));
     if(used&bit(i) && used&bit(j)){
       int f=bit(i)|bit(j)|bit(H[i])|bit(H[j]);
       bool ok=true;
       for(int k=0;k<n;k++)if((T[k]&f)==T[k])ok=false;
       if(ok)bad.insert(f);
     }
   }
   clauses.emplace(bad.begin(),bad.end());return;
 }
 for(int i=0;i<12;i++)if((T[s]&bit(i))&&!(used&bit(i)))
 for(int j=0;j<12;j++)if(i!=j&&(T[s]&bit(j))&&!(D[i]&D[j])){
   H[i]=j;D[i]|=bit(j);D[j]|=bit(i);
   search(s+1,used|bit(i));
   D[i]^=bit(j);D[j]^=bit(i);
 }
}
#ifndef COST36
int main(){
 int m;
 while(cin>>m){
   n=0;clauses.clear();
   for(int i=0;i<12;i++)assert(cin>>A[i]);
   for(int i=0;i<12;i++)for(int j=0;j<i;j++)if(A[i]&bit(j))
      for(int l=0;l<j;l++)if(A[i]&A[j]&bit(l))T[n++]=bit(i)|bit(j)|bit(l);
   search(0,0);
   cout<<clauses.size()<<" ";
   for(auto &c:clauses)if(c.size()==1)cout<<c[0]<<" ";
   cout<<endl;
 }
}
#endif
