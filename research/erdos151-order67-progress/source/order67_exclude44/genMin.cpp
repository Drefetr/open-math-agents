#include "peel.hpp"
#include "fastHeads.hpp"
int d,low,high,baseid,shard,mod;G a;
#include "base13.hpp"
vector<int> rows;
long long stats[50][5];
int table[7][1<<15];
int code(int h){
 int pos[7];int n=0,c=0;
 for(;h;h&=h-1){
   int i=lo(h);
   for(int j=0;j<n;j++)c=(c<<1)|((a[i]>>pos[j])&1);
   pos[n++]=i;
 }
 return c;
}
void load(const char *file){
 ifstream f(file);assert(f);
 int k,n=0;int last[8]={};
 while(f>>k){
  assert(k==5||k==6);a={};
  for(int i=0;i<k;i++)assert(f>>a[i]);
  int id=++last[k];array<int,7> p{};iota(p.begin(),p.end(),0);
  do{
    int c=0;
    for(int i=0;i<k;i++)for(int j=0;j<i;j++)c=(c<<1)|((a[p[i]]>>p[j])&1);
    assert(!table[k][c]||table[k][c]==id);
    table[k][c]=id;
  }while(next_permutation(p.begin(),p.begin()+k));
  n++;
 }
 assert(n==49&&last[6]==35&&last[5]==14);
}
bool valid(int i){
 int h=a[i],k=pc(h);
 if(k>=5){
   int c=table[k][code(h)];
   if(!c||(k==d&&c>baseid))return false;
 }
 for(int p=h;p;p&=p-1)if(pc(a[lo(p)]&h)>4)return false;
 return true;
}
void finalGraph(int e){
 auto &s=stats[e];s[0]++;
 int six=0;
 for(int i=0;i<13;i++){
   if(!valid(i))return;
   if(pc(a[i])==6&&++six>4)return;
 }
 s[1]++;
#ifndef NOHEADS
 FastHeads z{};z.budget=2000;
 if(z.run(a.data()))return;
#endif
 s[2]++;
 cout<<e;
 for(int i=0;i<13;i++)cout<<" "<<a[i];
 cout<<"\n";
}
long long splitStep;
void grow(int i,int e,int last){
 int n=12-i;
 if(e+n*d<low)return;
 if(i==d+3&&((splitStep++*2654435761ULL)>>16)%mod!=shard)return;
 int avail=0,capa=0,deficit=0,required=0,six=(d==6);
 for(int j=0;j<i;j++){
    int k=pc(a[j]);if(k==6&&++six>4)return;
    if(k<d){avail|=bit(j);capa+=min(n,d-k);deficit+=max(0,d-k-n);}
    if(k==d||(n==1&&k>=5))if(!valid(j)){
       if(k==d)return;
       required|=bit(j);
    }
 }
 if(deficit>13*d-2*low||e+capa+n*(n-1)/2<low)return;
 int minrow=(low-e-n*(n-1)/2+n-1)/n-(i-d);
 int must=required&(bit(d)-1);
 for(int r=last;r<(int)rows.size();r++){
   int b=rows[r],k=pc(b);
   if(k<minrow)break;
   if((b&~avail)||(must&~b))continue;
   if(!extend(i,b))continue;
   int opts=avail&~(bit(d)-1);
   if(e+k+pc(opts)+(n-1)*d<low)continue;
   for(int p=opts;p;p&=p-1)if(!indep(a,b&a[lo(p)]))opts^=p&-p;
   if(e+k+pc(opts)+(n-1)*d<low)continue;
   for(int p=opts;;p=(p-1)&opts){
     int m=b|p,w=pc(m);
     if(w<=d&&e+w+(n-1)*d>=low&&e+w<=high&&!(required&~m)&&(!p||tf(a,m))){
       a[i]=m;
       for(int q=m;q;q&=q-1)a[lo(q)]|=bit(i);
       if(i==11)finalGraph(e+w);else grow(i+1,e+w,r);
       for(int q=m;q;q&=q-1)a[lo(q)]^=bit(i);
       a[i]=0;
     }
     if(!p)break;
   }
 }
}
int main(int argc,char**argv){
 assert(argc==6);load(argv[1]);
 low=atoi(argv[2]);high=atoi(argv[3]);shard=atoi(argv[4]);mod=atoi(argv[5]);
 assert(low>=28&&high<=32&&low<=high&&0<=shard&&shard<mod);
 while(cin>>d){
  assert(d==5||(d==6&&low==32));
  a={};int sum=0;rows.clear();
  for(int i=0;i<d;i++){
    assert(cin>>a[i]);sum+=pc(a[i]);a[i]|=bit(12);
  }
  a[12]=bit(d)-1;
  baseid=table[d][code(a[12])];assert(baseid);splitStep=10007*baseid;
  for(int i=0;i<bit(d);i++)rows.push_back(i);
  sort(rows.begin(),rows.end(),[](int x,int y){return make_pair(pc(x),x)>make_pair(pc(y),y);});
  setupOrbits();grow(d,d+sum/2,0);
 }
 for(int i=low;i<=high;i++)cerr<<i<<" "<<stats[i][0]<<" "<<stats[i][1]<<" "<<stats[i][2]<<"\n";
}
