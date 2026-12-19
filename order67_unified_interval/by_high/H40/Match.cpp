#include <bits/stdc++.h>
using namespace std;
using Row=array<int,13>;
const int U=1048576;
int root(int x){return x/100/U;}
int common(int x){return x/100%U;}
int supply(int x){return x/10%10;}
int need(int x){return x%10;}
int key(int a,int b,int c){return (a*5+b)*U+c;}
int main(int argc,char**argv){
 ifstream in(argv[1]);vector<Row>A;
 for(Row r{};in>>r[0];){
   for(int j=1;j<=r[0];j++)in>>r[j];
   assert(in); A.push_back(r);
 }
 for(;;){
  unordered_map<int,array<int,10>> offers;
  map<int,int> counts;
  for(auto &r:A){
   int d=r[0];counts[d]++;
   for(int j=1;j<=d;j++){
    int x=r[j];auto &t=offers[key(d-8,root(x),common(x))];
    for(int w=need(x);w<10;w++)t[w]=max(t[w],1+supply(x));
   }
  }
  for(auto k:counts)cerr<<k.first<<":"<<k.second<<" ";cerr<<endl;
  int m=0;
  for(auto &r:A){
   int d=r[0];bool good=true;
   for(int j=1;j<=d;j++){
    int x=r[j];auto it=offers.find(key(root(x),d-8,common(x)));
    if(it==offers.end()||it->second[supply(x)]<=need(x)){good=false;break;}
   }
   if(good)A[m++]=r;
  }
  if(m==(int)A.size())break;
  A.resize(m);
 }
 sort(A.begin(),A.end());A.erase(unique(A.begin(),A.end()),A.end());
 for(auto &r:A){for(int j=0;j<=r[0];j++)cout<<r[j]<<" ";cout<<'\n';}
}
