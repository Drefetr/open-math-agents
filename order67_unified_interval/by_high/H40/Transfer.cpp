#include <bits/stdc++.h>
using namespace std;
int pc(int m){return __builtin_popcount(m);}
int g[12],cost[4096],n;
void init(){
 for(int s=1;s<(1<<n);s++){
  int i=__builtin_ctz(s);
  cost[s]=cost[s&(s-1)]+pc(g[i]&s);
 }
}
bool strong(int m){
 if(pc(m)<8)return false;
 for(int s=m;s;s=(s-1)&m)if(cost[s]+cost[m^s]<=1)return false;
 return true;
}
int triple[12],pr[12][4096];
int cap(int i){
 int m=((1<<n)-1)^(1<<i);
 triple[i]=0;
 if(pc(g[i])<=3){
   int id=0;
   for(int r=g[i];;r=(r-1)&g[i]){
     pr[i][r]=1<<id;
     if(strong(m^r))triple[i]|=1<<id;
     id++;
     if(!r)break;
   }
   return pc(triple[i]);
 }
 if(!strong(m))return 0;
 int v=1;
 for(int a=g[i];a;a&=a-1)if(strong(m^(a&-a)))v++;
 return v;
}
// For each degree and incident label, store possible reverse supplies at small roots.
unsigned char offers[3][2][1<<19][10];
void load(const char* path){
 ifstream file(path);int d;
 while(file>>d){
  for(int i=0;i<d;i++){
   int x;file>>x;
   int b=(x/100)>>20,code=(x/100)&1048575;
   if(b<2)continue;
   assert(code<(1<<19));
   for(int j=x%10;j<=9;j++)offers[b-2][d-8][code][j]=max<int>(offers[b-2][d-8][code][j],1+x/10%10);
  }
 }
}
int limit,trigger,cc[12],D[12],h,f,full,M=120;
// Missing neighbours after loss of the root. D stores degree minus eight.
int gone(int s){
 int old;
 do{
 old=s;
 for(int i=0;i<n;i++)if(pc(g[i]&s)>=D[i])s|=1<<i;
 }while(s!=old);
 return s;
}
bool good(int s){
 int z=n-cost[s];for(int a=s;a;a&=a-1)z+=7+D[__builtin_ctz(a)];
 return M-z>=65;
}
long long count1,count2;
// Missing before loss of centre. Force weight-zero and weight-one losses.
int marked[4096],epoch;
int forceStarts(int known,int light,int nine){
 for(int a=full^known;a;a&=a-1){
    int s=a&-a,old;
    do{
       old=s;
       for(int b=(light|nine)&~s;b;b&=b-1){
          int j=__builtin_ctz(b);
          if(pc(g[j]&s)>(nine>>j&1))s|=1<<j;
       }
    }while(old!=s && pc(s)<=n-8);
    if(pc(s)>n-8){known|=a&-a;continue;}
    if(abs(marked[s])!=epoch)marked[s]=strong(full^s)?epoch:-epoch;
    if(marked[s]<0)known|=a&-a;
 }
 return known;
}


// Retain root, allow prescribed positions to have arbitrary degree.
int viable(int s,int fixed){
  int old;
  do{
    old=s;
    for(int a=full&~(s|fixed);a;a&=a-1){
      int j=__builtin_ctz(a);
      if(pc(g[j]&s)>D[j])s|=1<<j;
    }
    if(n-pc(s)<8)return 0;
  }while(s!=old);
  if(abs(marked[s])!=epoch)marked[s]=strong(full^s)?epoch:-epoch;
  if(marked[s]<0)return 0;
  if(n-pc(s)==8){
    int light=0;
    for(int a=full&~(s|fixed);a;a&=a-1){
     int j=__builtin_ctz(a); if(pc(g[j]&s)==D[j])light|=1<<j;
    }
    for(int a=light;a;a&=a-1){
     int j=__builtin_ctz(a);
     if(pc(g[j]&~s)>3 || pc(g[j]&light)>1)return 0;
    }
  }
  return 1;
}
void rec(int i,int sum){
 if(sum>limit ||(n==9&&sum==16&&sum>pc(h)+pc(f)+1))return;
 if(i<n){
  int z=(h>>i&1)+(f>>i&1);
  for(int x=z;x<=(z==2?4:z);x++){D[i]=x;rec(i+1,sum+x+(n==11?max(x-2,0):0));}
  return;
 }
 count1++;
 if(n==10&&sum==15&&sum>pc(h)+pc(f))return;
 // Union of required individual pair tests, never joint removal.
 int codes[12];
 for(int j=0;j<n;j++){
    int code=0;
    for(int a=g[j];a;a&=a-1)code+=1<<(4*D[__builtin_ctz(a)]);
    codes[j]=code;
    if(n>=10&&D[j]<2&&!offers[n-10][D[j]][code][9])return;
 }
 int must=0,dual[12]={},closed=0,extra[12]={},tr=trigger;
 for(int a=full^tr;a;a&=a-1)if(!viable(a&-a,0))tr|=a&-a;
 for(int a=tr;a;a&=a-1){
  int v=__builtin_ctz(a);
  auto ok=[&](int s){return good(s)&&26-pc(s)-(7+D[v]-pc(g[v]))-pc(g[v]&~s)>=11;};
  int s=gone(a&-a);if(!ok(s))return; if(s==full)closed|=a&-a;
  for(int b=full^s;b;b&=b-1)if(!ok(gone(s|(b&-b)))){
   must|=b&-b;
   int j=__builtin_ctz(b);if(pc(g[j])<=3){
      int sub=g[j]&s;
      if(sub==g[j]&&(sub&(a&-a)))extra[j]=1;
      for(int a=sub;;a=(a-1)&sub){dual[j]|=pr[j][a];if(!a)break;}
   }else dual[j]|=g[j]&s;
  }
 }
 if(n<=9 && pc(closed)>=7){
    int remaining=M-8*n+cost[full];
    for(int j=0;j<n;j++)remaining-=D[j];
    if(n==8 && pc(closed)==8 && remaining<=68){
      int budget=remaining-65,shortage=0;
      for(int j=0;j<n;j++)shortage+=max(0,6-(7+D[j]-pc(g[j])));
      if(budget<=1 || shortage>budget)return;
    }
    if(remaining==65 && ((n==8&&pc(closed)==7)||(n==9&&pc(closed)>=8)))return;
 }
 count2++;
 vector<int> row={n};
 for(int j=0;j<n;j++){
  int code=codes[j];
  int demand=(pc(g[j])<=3?extra[j]:(must>>j&1))+pc(dual[j]);
  int sup=0;
  // Across xy all common positions are unprescribed and lose x.
  int fixed=full^g[j];
  if(cc[j]){
    if(pc(g[j])<=3){
      for(int a=g[j];;a=(a-1)&g[j]){
        sup+=viable((1<<j)|a,fixed);
        if(!a)break;
      }
    }else if(viable(1<<j,fixed)){
      sup++;
      for(int a=g[j];a;a&=a-1)sup+=viable((1<<j)|(a&-a),fixed);
    }
  }
  if(pc(g[j])<=3 && sup==(1<<pc(g[j]))){
    for(int a=g[j];a;a&=a-1){
     int v=__builtin_ctz(a);
     if(viable(g[j]|(1<<j),g[v])){sup++;break;}
    }
  }
  if(n>=10&&D[j]<2&&offers[n-10][D[j]][code][sup]<=demand)return;
  row.push_back(((D[j]<<20)+code)*100+sup*10+demand);
 }
 sort(row.begin()+1,row.end());
 for(int x:row)cout<<x<<" ";cout<<'\n';
}
void small(string path){
 ifstream file(path);string s;while(getline(file,s)){
 istringstream r(s);r>>n;for(int i=0;i<n;i++)r>>g[i];int dummy,forced;r>>h>>dummy>>forced;full=(1<<n)-1;init();trigger=0;limit=16;
 for(int i=0;i<n;i++){cc[i]=cap(i);if(!cc[i]||(g[i]&~h))trigger|=1<<i;}
 int orig=trigger;for(f=h;;f=(f-1)&h){if(!(forced&~f)&&pc(f)+pc(h)<=16){++epoch;trigger=forceStarts(orig,full^h,h^f);rec(0,0);}if(!f)break;}
 }
}
int main(int argc,char**argv){
 ios::sync_with_stdio(false);assert(argc==4);M=stoi(argv[3]);if(string(argv[1])=="-"){small(argv[2]);return 0;}load(argv[2]);ifstream links(argv[1]);string s;
 while(getline(links,s)){
  istringstream r(s);n=0;int a;while(r>>a)g[n++]=a;
  if(n<10)continue;
  full=(1<<n)-1;limit=n==12?6:n==11?14:15;int lim=limit,forced=0;bool ready=false;
  for(int i=0;i<n;i++)if(pc(g[i])>4)forced|=1<<i;
  if(pc(forced)>lim)continue;
  init();
  int cut[4096],room[4096],extra[4096],large[4096];
  // For each light mask, collect starts that force loss of the root.
  int starts[4096]={};
  for(int i=0;i<n;i++){

    for(int m=g[i];;m=(m-1)&g[i]){
     if(!strong(full^(1<<i)^m))for(int o=full^g[i];;o=(o-1)&(full^g[i])){
        starts[m|o]|=1<<i;if(!o)break;
     }
     if(!m)break;
    }
  }
  for(int u=0;u<=full;u++){
   int z=full^u;
   cut[u]=cost[full]-cost[z]-cost[u];
   extra[u]=large[u]=0;
   for(int a=u;a;a&=a-1){
     int c=pc(g[__builtin_ctz(a)]&z);
     if(c)large[u]|=a&-a;
     if(c>3)extra[u]+=20;
     if(n==11&&c>1)extra[u]+=c-1;
   }
   room[u]=M-65-n-7*pc(z)+cost[z]+pc(u);
  }
  for(int L=full^forced;;L=(L-1)&(full^forced)){
    h=full^L;int q=pc(h);
    if(q<=lim){
      int t=starts[L],k=lim-q;
      if(t)for(int u=h;;u=(u-1)&h){
        if(cut[u]+extra[u]<=k&&room[u]>=q)t&=u;
        if(!t||!u)break;
      }
      if(!t){
       ++epoch;int base=forceStarts(starts[L],L,0);
       if(base)for(int u=h;;u=(u-1)&h){
        if(cut[u]+extra[u]<=k&&room[u]>=q)base&=u;
        if(!base||!u)break;
       }
       if(base){if(!L)break;continue;}
       int initial=forceStarts(starts[L],L,0);
       if(!ready){for(int j=0;j<n;j++)cc[j]=cap(j);ready=true;}
       int force=0;for(int j=0;j<n;j++)if(pc(g[j])>=6)force|=1<<j;
       for(f=h;;f=(f-1)&h){if(q+pc(f)<=lim&&!(force&~f)){
         trigger=forceStarts(initial,L,h^f);int rest=trigger;
         if(rest)for(int u=h;;u=(u-1)&h){
            if(!(large[u]&~f)&&cut[u]+extra[u]+pc(f&~large[u])<=k&&room[u]>=q+pc(f&~u))rest&=u;
            if(!rest||!u)break;
         }
         if(!rest)rec(0,0);
       }if(!f)break;}
      }
    }
    if(!L)break;
  }
 }
 cerr<<count1<<" "<<count2<<endl;
}
