#define TRANSFER_LIB
#include "transfer.cpp"
// Use endpoint weights simultaneously. A surviving graph must have one
// assignment, one profile and a joint set of admissible centre rows.
int outside[12], demand,twice,used[4096],step,limitE;
int lowWt[12], profileS, nHeavy, nTens;
vector<int> pool[12];
int hits[4096];
int graphHeavy;
bool strong;
#ifdef FINISH37
bool final37;
int lightOnly;
set<W::Sig> tied;
void readTied(){
 ifstream f("tied37.txt");int n;
 while(f>>n){
   W::Sig z{};assert(n>=3&&n<=7);
   for(int i=0;i<n;i++)assert(f>>z[i]);
   tied.insert(z);
 }
 assert(tied.size()>10);
}
bool canTie(int i){
 W::Sig z{};int n=0;
 for(int h=a[i];h;h&=h-1){
   for(int p=a[lo(h)]&a[i];p;p&=p-1)z[n]+=1<<(4*pc(a[lo(p)]&a[i]));
   n++;
 }
 sort(z.begin(),z.begin()+n);
 return tied.count(z);
}
#endif
map<Key,int> extra;
int detail[4096][12];
int typ[4096];
void readOwner(char* path){
 ifstream g(path);
 int k,q,n,u;
 while(g>>k>>q>>n>>u){
   Key z{};z[0]=n;z[1]=u;for(int i=0;i<n;i++)assert(g>>z[2+i]);
   extra[z]|=bit(3*q+k);
 }
 assert(extra.size()>100);
}
int types(int m){
 int z=owner[m]&weightMask;
#ifdef FINISH37
 if(final37){
   if(m&lightOnly)z&=1;
   if(sum(m)>profileS-2)z&=3;
   for(int k=0;k<3;k++)if(7+k-pc(m)<3||7+k-pc(m)>5)z&=~bit(k);
 }
#endif
 for(int p=m;p&&z;p&=p-1){
    int i=lo(p),slack=12-(w[i]!=0)-sum(a[i]);
    z&=bit(min(slack,2)+1)-1;
    int u=0;
    for(int j=(outside[i]==2);j<outside[i];j++)u|=detail[m][i]>>(3*j);
    z&=u;
    for(int q=m&a[i];q;q&=q-1){
       int j=lo(q),c=pc(a[i]&a[j]);
       if(c>=5||(c==4&&max(w[i],w[j])<=1)||(c>=3&&!w[i]&&!w[j]))return 0;
    }
 }
 return z;
}
bool prepare(int m){
 if(used[m])return used[m]>0;
 used[m]=-1;
 if(!usable(m))return false;
 for(int p=m;p;p&=p-1){
   int i=lo(p);
   if((graphHeavy&~(bit(i)|a[i]))){
     for(int q=graphHeavy&~(bit(i)|a[i])&m;q;q&=q-1)
       if(pc(a[i]&a[lo(q)])+1>5+w[i])return false;
   }
   if(sum(a[i])==12-(w[i]!=0)&&!(owner[m]&1))return false;
 }
 if(strong&&!(typ[m]=types(m)))return false;
 int h=0;
 for(int p=m&demand;p;p&=p-1){
   int i=lo(p);
   if(strong&&!(typ[m]&((detail[m][i]>>3)|(outside[i]==3?(detail[m][i]>>6):0))))continue;
   if((!req[i]||!peel(a,m^bit(i)))&&(root(i,m)&bit(w[i]))&&testDirect(i,m))h|=bit(i);
 }
 if(!h||((twice&m)&~h))return false;
 hits[m]=h;used[m]=1;return true;
}
vector<int> selected;
#include "contactTriples.hpp"
bool jointSearch(int d,int two,int rem){
 if(!d||++step>(strong?50000:2000))return true;
 if(!strong&&pc(d)+pc(two)>4*rem)return false;
 int i=lo(two?two:d);
 for(int m:pool[i]){
   int cost=pc(m)-3;if(cost>rem||!prepare(m)||!(hits[m]&bit(i)))continue;
   bool good=true;
   if(strong){
      int k=lo(typ[m]);
      for(int r:selected)k+=lo(typ[r]);
      if(k>profileS||selected.size()>=10)continue;
#ifdef FINISH37
      if(final37){
        int need[8]={};
        for(int r:selected)need[typ[r]]++;
        need[typ[m]]++;
        for(int h=1;h<8;h++){
           int num=0;
           for(int t=h;t;t=(t-1)&h)num+=need[t];
           if(num>((h&1?10-nHeavy:0)+(h&2?nHeavy-nTens:0)+(h&4?nTens:0)))good=false;
        }
        if(!good)continue;
      }
#endif
      for(int p=m;p;p&=p-1){
         int j=lo(p),count=1;
         for(int r:selected)count+=r>>j&1;
         if(count>outside[j])good=false;
         else if(exactStage&&outside[j]<=3&&!tupleOK(j,m))good=false;
      }
      if(!good)continue;
   }
   for(int p=m&twice;p;p&=p-1){
     int v=lo(p),count=0;
     if(!(m&a[v])){good=false;break;}
     for(int r:selected)if(r&bit(v)){
       if(++count>1||!indep(a,r&m)){good=false;break;}
       for(int q=a[v]&~(r|m);q;q&=q-1)
          if(pc(a[v]&a[lo(q)])<2)good=false;
     }
     if(!good)break;
   }
   if(!good)continue;
   selected.push_back(m);
   bool yes=jointSearch((d&~hits[m])|two,two&~hits[m],rem-cost);
   selected.pop_back();
   if(yes)return true;
 }
 return false;
}
#ifdef SUPPORT36
#include "support36.hpp"
#endif
int tested;
bool feasible(){
#ifdef TRIPLE36
 if(!W::complete36(nHeavy-nTens,nTens))return false;
#endif
 demand=twice=0;graphHeavy=0;
 int slots=0,light=0;
 for(int i=0;i<12;i++){
   int cap=12-(w[i]!=0)-sum(a[i]),c=8+w[i]-pc(a[i]);
   if(cap<0)return false;
   if(!w[i])light|=bit(i);
   outside[i]=c;
   if(c==2)for(int p=a[i];p;p&=p-1)if(!(a[i]&a[lo(p)]))return false;
   if((strong||req[i])&&c<=3){
     demand|=bit(i);if(c==2)twice|=bit(i);
   }
   if(w[i]==2)graphHeavy|=bit(i);
   slots+=min(cap,min(nHeavy,c)+min(nTens,c));
 }
 if(slots<3*profileS||(!strong&&pc(demand)+pc(twice)>4*charge))return false;
 for(int p=light;p;p&=p-1)for(int q=light&a[lo(p)];q;q&=q-1){
   int h=a[lo(p)]&a[lo(q)];if(pc(h)>3||pc(h&light)>1)return false;
 }
 for(int p=graphHeavy;p;p&=p-1){
   int x=lo(p),Y=full&~(a[x]|bit(x)),total=0;
   if(sum(a[x])>limitE)return false;
#ifdef FAMILY38
   if(sum(a[x])==limitE&&W::largestT[x]<W::minT)return false;
#endif
   for(int q=Y;q;q&=q-1){
     int j=lo(q),r=a[j]&Y;
     if(pc(r)+outside[j]<3)return false;
     if(pc(r)+outside[j]==3){
       int z=0;for(int h=r;h;h&=h-1)z+=pc(r&a[lo(h)]);
       if(z>2)return false;
     }
     total+=outside[j];
   }
   if(total<pc(a[x]))return false;
 }
#ifdef FINISH37
 lightOnly=0;
 if(final37)for(int p=graphHeavy;p;p&=p-1){
    int i=lo(p),slack=profileS-sum(a[i]);
    if(slack==0||(slack==1&&!canTie(i)))lightOnly|=bit(i);
 }
#endif
 if(++tested>(strong?200000:5000))return true;
 heavy=graphHeavy;
 memset(used,0,sizeof used);step=0;
 if(!jointSearch(demand,twice,charge))return false;
#ifdef SUPPORT36
 return allSupport();
#else
 return true;
#endif
}
bool assign(int i,int n0,int n1,int n2){
 if(i<0)return feasible();
 if(n0<0||n1<0||n2<0)return false;
 for(int k=lowWt[i];k<3;k++)if(allow[i]&bit(k)){
   if(!(k==0?n0:k==1?n1:n2))continue;
   w[i]=k;bool ok=true;
   for(int p=a[i]|bit(i);p;p&=p-1){
     int j=lo(p);
     if(sum(a[j])>(w[j]==2?min(limitE,11):12-(w[j]!=0))){ok=false;break;}
   }
   if(ok&&assign(i-1,n0-(k==0),n1-(k==1),n2-(k==2)))return true;
   w[i]=lowWt[i];
 }
 return false;
}
bool cross(int e,bool extremal){
 for(int i=0;i<12;i++){
   lowWt[i]=w[i];pool[i].clear();
   for(int m:rows[i])if(pc(m)>=(strong?3:4)&&usable(m)){
     pool[i].push_back(m);
     if(strong)for(int p=m;p;p&=p-1)detail[m][lo(p)]=extra[key(a,m,lo(p))];
   }
 }
 int maxCharge=charge;tested=0;
 for(auto [c,x,y,z,j,k]:W::domain[e]){
   if(c>maxCharge||sum(full)>y+2*z)continue;
   charge=c;profileS=j+2*k;nHeavy=j+k;nTens=k;
   weightMask=1|(j?2:0)|(k?4:0);
   limitE=32+(y+2*z+2+profileS)/2-(extremal?e:26);
#ifdef FAMILY38
   W::setLimit38(profileS,charge);limitE=W::lim;
#endif
#ifdef FINISH37
   final37=exactStage&&W::minT==20;
#endif
   if(assign(11,x,y,z))return true;
 }
 return false;
}
int main(int argc,char**argv){
#ifdef FINISH37
 readTied();
#endif
 assert(argc>=5&&argc<=7);exactStage=argc==7;if(exactStage)dat.open(argv[6]);strong=argc>=6;if(strong)readOwner(argv[5]);init(argv);budget=atoi(argv[3]);int e,cap,n=0,v=0;
 while(cin>>e>>cap){
#ifdef TRIPLE36
   assert(cin>>W::forced);
#endif
   for(int i=0;i<12;i++)assert(cin>>a[i]);
   if(exactStage)loadTriples();
   if(run(e,cap)!=3)continue;
#ifdef SUPPORT36
   buildSupport();
#endif
   n++;
   if(cross(e,atoi(argv[4]))){
     cout<<e<<" "<<cap;
#ifdef TRIPLE36
     cout<<" "<<W::forced;
#endif
     for(int i=0;i<12;i++)cout<<" "<<a[i];cout<<"\n";v++;
   }
 }
 cerr<<n<<" "<<v<<endl;
}
