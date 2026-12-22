#pragma once
// Shared residual operations. Vertices 0..10 form the base, 11 and 12 are added.
#include <bits/stdc++.h>
#include "heads.hpp"
using namespace std;
using G=array<int,13>;
using ll=unsigned long long;
constexpr int L=2048;
int bit(int x){return 1<<x;}
int pc(int x){return __builtin_popcount(x);}
int lo(int x){return __builtin_ctz(x);}
G graph(ll t){
 G a{};
 for(int i=0,k=0;i<11;i++)for(int j=0;j<i;j++,k++)if(t>>k&1)
    a[i]|=bit(j),a[j]|=bit(i);
 return a;
}
bool indep(const G &a,int m){
 for(int p=m;p;p&=p-1)if(a[lo(p)]&m)return false;
 return true;
}
bool tf(const G &a,int m){
 for(int p=m;p;p&=p-1)if(!indep(a,a[lo(p)]&m))return false;
 return true;
}
bool peel(const G& a,int m){
 if(indep(a,m))return true;
 for(int p=m;p;p&=p-1)if((a[lo(p)]&m)==(m^(p&-p))&&indep(a,m^(p&-p)))return true;
 return false;
}
bool joint(const G &a,int i,const vector<int>& masks,bool two){
 int need=0,h=a[i];
 for(int p=h;p;p&=p-1){
   int d=pc(a[lo(p)]&h);
   if(!d && two)return false;
   if(d==1)need|=p&-p;
 }
 for(int p:masks){
   if(!(p&h))continue;
   for(int q:masks)if((q&h)&&!(p&q&h)&&indep(a,p&q)&&(!two||!(need&~(p|q))))return true;
 }
 return false;
}
