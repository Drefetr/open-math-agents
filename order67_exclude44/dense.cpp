#include "peel.hpp"
#ifdef FASTHEADS
#include "fastHeads.hpp"
#endif
int d,low,high; G a; vector<int> rows;
long long stats[49][5];
// Root at a lexicographically maximal maximum-degree neighbourhood.
array<int,8> rank37(int i){
 array<int,8> z{};int j=0;
 for(int h=a[i];h;h&=h-1){
    int v=lo(h);z[j++]=8*pc(a[v])+pc(a[v]&a[i]);
 }
 sort(z.begin(),z.end());return z;
}
void finalGraph(int e){
 auto &s=stats[e];s[0]++;
 for(int i=0;i<12;i++){
   if(peel(a,a[i]))return;
   for(int h=a[i]&(bit(i)-1);h;h&=h-1)
     if(pc(a[i]&a[lo(h)])>5)return;
 }
 if(low<=37){
    auto best=rank37(11);
    for(int i=0;i<11;i++)if(pc(a[i])==d&&rank37(i)>best)return;
 }
 s[1]++;
#ifdef FASTHEADS
 FastHeads z{};z.budget=2000;
#else
 Screen z{};z.budget=4000;
#endif
 if(z.run(a.data()))return;
 s[2]++;
 cout<<e;
 for(int i=0;i<12;i++)cout<<" "<<a[i];
 cout<<"\n";
}
#ifdef BASE_ORBITS
#include "baseOrbits.hpp"
#endif
void grow(int i,int e,int last){
 if(i==11){if(e>=low&&e<=high)finalGraph(e);return;}
 int n=11-i;
 // remaining vertices have at most n*d incident edges in total
 if(e+n*d<low)return;
 if(low<=35&&d<=6){
   int deficit=0;
   for(int j=0;j<i;j++)deficit+=max(0,d-pc(a[j])-n);
   if(deficit>12*d-2*low)return;
 }
 if(low==36&&d==6)
   for(int j=0;j<i;j++)if(pc(a[j])+n<6)return;
 int avail=0;
 for(int j=0;j<i;j++)if(pc(a[j])<d)avail|=bit(j);
 int minrow=(low-e-n*(n-1)/2+n-1)/n-(i-d);
 for(int r=last;r<(int)rows.size();r++){
   int b=rows[r],k=pc(b);
   if(k<minrow)break;
   if(b&~avail)continue;
#ifdef BASE_ORBITS
   if(!extend(i,b))continue;
#else
   if(low<=36){
     // Among equal columns so far, take the higher bit first.
     bool skip=false;
     for(int q=b;q&&!skip;q&=q-1)
       for(int v=lo(q)+1;v<d;v++)
         if(!(b&bit(v))&&a[v]==a[lo(q)]){skip=true;break;}
     if(skip)continue;
   }
#endif
   int opts=avail&~(bit(d)-1);
   if(e+k+pc(opts)+(n-1)*d<low)continue;
   for(int p=opts;p;p&=p-1)if(!indep(a,b&a[lo(p)]))opts^=p&-p;
   for(int p=opts;;p=(p-1)&opts){
     int m=b|p,w=pc(m);
     if(w<=d&&e+w+(n-1)*d>=low&&e+w<=high&&(!p||tf(a,m))){
       a[i]=m;for(int q=m;q;q&=q-1)a[lo(q)]|=bit(i);
       grow(i+1,e+w,r);
       for(int q=m;q;q&=q-1)a[lo(q)]^=bit(i);
       a[i]=0;
     }
     if(!p)break;
   }
 }
}
int main(int argc,char**argv){
 assert(argc==2||argc==3);low=atoi(argv[1]);assert(low>=28);
 high=argc==3?atoi(argv[2]):(low>=39?48:low);
 assert(low<=high&&high<=48);
 while(cin>>d){
   assert((low<=30&&d==5)||(low<=36&&d==6)||d==7||d==8);a={};int sum=0;rows.clear();
   for(int i=0;i<d;i++){
     assert(cin>>a[i]);sum+=pc(a[i]);a[i]|=bit(11);
   }
   a[11]=bit(d)-1;
   for(int i=0;i<bit(d);i++)if(tf(a,i))rows.push_back(i);
   sort(rows.begin(),rows.end(),[](int x,int y){return make_pair(pc(x),x)>make_pair(pc(y),y);});
#ifdef BASE_ORBITS
   setupOrbits();
#endif
   grow(d,d+sum/2,0);
 }
 for(int i=low;i<=48;i++)if(stats[i][0])cerr<<i<<" "<<stats[i][0]<<" "<<stats[i][1]<<" "<<stats[i][2]<<"\n";
}
