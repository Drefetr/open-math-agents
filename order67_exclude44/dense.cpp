#include "peel.hpp"
int d,low; G a; vector<int> rows;
long long stats[49][5];
void finalGraph(int e){
 auto &s=stats[e];s[0]++;
 for(int i=0;i<12;i++){
   if(peel(a,a[i]))return;
   for(int h=a[i]&(bit(i)-1);h;h&=h-1)
     if(pc(a[i]&a[lo(h)])>5)return;
 }
 s[1]++;
 Screen z{};z.budget=4000;
 if(z.run(a.data()))return;
 s[2]++;
 cout<<e;
 for(int i=0;i<12;i++)cout<<" "<<a[i];
 cout<<"\n";
}
void grow(int i,int e,int last){
 if(i==11){if(low!=38||e==38)finalGraph(e);return;}
 int n=11-i;
 // remaining vertices have at most n*d incident edges in total
 if(e+n*d<low)return;
 int avail=0;
 for(int j=0;j<i;j++)if(pc(a[j])<d)avail|=bit(j);
 int minrow=(low-e-n*(n-1)/2+n-1)/n-(i-d);
 for(int r=last;r<(int)rows.size();r++){
   int b=rows[r],k=pc(b);
   if(k<minrow)break;
   if(b&~avail)continue;
   int opts=avail&~(bit(d)-1);
   for(int p=opts;p;p&=p-1)if(!indep(a,b&a[lo(p)]))opts^=p&-p;
   for(int p=opts;;p=(p-1)&opts){
     int m=b|p,w=pc(m);
     if(w<=d&&e+w+(n-1)*d>=low&&tf(a,m)){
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
 assert(argc==2);low=atoi(argv[1]);assert(low>=38);
 while(cin>>d){
   assert(d==7||d==8);a={};int sum=0;rows.clear();
   for(int i=0;i<d;i++){
     assert(cin>>a[i]);sum+=pc(a[i]);a[i]|=bit(11);
   }
   a[11]=bit(d)-1;
   for(int i=0;i<bit(d);i++)if(tf(a,i))rows.push_back(i);
   sort(rows.begin(),rows.end(),[](int x,int y){return make_pair(pc(x),x)>make_pair(pc(y),y);});
   grow(d,d+sum/2,0);
 }
 for(int i=low;i<=48;i++)if(stats[i][0])cerr<<i<<" "<<stats[i][0]<<" "<<stats[i][1]<<" "<<stats[i][2]<<"\n";
}
