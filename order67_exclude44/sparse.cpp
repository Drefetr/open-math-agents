#include "peel.hpp"
G a{},d{};
long long seqs,complete,fail;int shard=0,parts=1;
vector<int> comb[13][13];
void dfs(int i){
 if(i==12){
   complete++;
   Screen z{};z.budget=100000;
   if(!z.run(a.data())){
     fail++;for(int j=0;j<12;j++)cout<<(j?" ":"")<<a[j];cout<<"\n";
   }
   return;
 }
 int need=d[i]-pc(a[i]);
 if(need<0||need>11-i)return;
 int avail=0,must=0,equal=0;
 for(int j=i+1;j<12;j++){
   int rem=d[j]-pc(a[j]);
   if(rem>11-i)return;
   if(rem==11-i)must|=bit(j);
   if(rem>0)avail|=bit(j);
   if(j>i+1&&d[j]==d[j-1]&&a[j]==a[j-1])equal|=bit(j);
 }
 if(pc(must)>need||pc(avail)<need)return;
 for(int m:comb[i][need]){
   if((must&~m)||(m&~avail)||(m&equal&~(m<<1)))continue;
   // Successive vertices in one degree class with equal earlier columns
   // are ordered by decreasing adjacency string (omit the pair itself).
   if(i&&d[i]==d[i-1]&&(a[i]&(bit(i-1)-1))==(a[i-1]&(bit(i-1)-1))){
      int prev=a[i-1]&~(bit(i+1)-1),x=m^prev;
      if(x&&(m&(x&-x)))continue;
   }
   a[i]|=m;
   for(int p=m;p;p&=p-1)a[lo(p)]|=bit(i);
   bool ok=tf(a,a[i]);
   for(int j=0;ok&&j<=i;j++){
      int h=a[j],future=h&~(bit(i+1)-1);
      if(pc(future)<=1){if(peel(a,h))ok=false;}
      else if(d[j]==3){
        int n=0;for(int p=h;p;p&=p-1)n+=pc(h&a[lo(p)]);
        if(n>2)ok=false;
      }
   }
   if(ok)dfs(i+1);
   for(int p=m;p;p&=p-1)a[lo(p)]^=bit(i);
   a[i]^=m;
 }
}
void degrees(int i,int s,int loD){
 if(s<loD*(12-i)||s>8*(12-i))return;
 if(i==12){if(seqs++%parts==shard)dfs(0);return;}
 for(d[i]=loD;d[i]<=8;d[i]++)degrees(i+1,s-d[i],d[i]);
}
int main(int argc,char**argv){
 assert(argc==2||argc==4);if(argc==4){shard=atoi(argv[2]);parts=atoi(argv[3]);}
 for(int i=0;i<12;i++)for(int m=0;m<4096;m+=bit(i+1))comb[i][pc(m)].push_back(m);
 int e=atoi(argv[1]);degrees(0,2*e,3);
 cerr<<e<<" "<<seqs<<" "<<complete<<" "<<fail<<endl;
}
