#include <array>
#include <bitset>
#include <cassert>
#include <fstream>
#include <iostream>
#include <vector>
#include <algorithm>
using namespace std;
#ifdef NDEBUG
#error Enable assertions
#endif

int pc(int x) {return __builtin_popcount(x);}
struct Choice {int mask, base, limit;};
int n,g[10],p[10],t;
vector<Choice> choices;

// A bit in u corresponds to a free edge. Every other edge must be blue.
void lock_sets(){
    vector<pair<int,int>> E;
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(g[i]>>j&1)E.emplace_back(i,j);
    assert(E.size()==unsigned(t)&&t<=16);
    int N=1<<t;
    vector<int> ok(N);
    for(int s=0;s<(1<<n);s++){
        int ones=0,free=0,k=0;
        for(auto [x,y]:E){
            if((s>>x&1)!=(s>>y&1))free|=1<<k;
            else if(!(s>>x&1))ones|=1<<k;
            k++;
        }
        int z=free;
        while(true){ok[z|ones]=1;if(!z)break;z=(z-1)&free;}
    }
    for(int b=0;b<t;b++)for(int z=0;z<N;z++)if(z>>b&1)ok[z]&=ok[z^(1<<b)];
    choices.clear();
    for(int x=0;x<(1<<n);x++){
        int u=N-1,c=0;
        for(int i=0;i<n;i++)if(x>>i&1)c+=7-p[i];
        for(int j=0;j<t;j++)if(x>>E[j].first&1&&x>>E[j].second&1)u^=1<<j;
        if(!ok[u])continue;
        int maxcap=(pc(x)<=4||t-pc(u)<=3)?27:21;

        bool prev=false;
        for(auto W:choices)if((x&W.mask)==W.mask){prev=true;break;}
        if(!prev)choices.push_back({x,c,maxcap});
    }
}


#include <map>
#include <set>
#include <sstream>
using namespace std;
using U=unsigned long long;
struct Row{int idx,off;};
map<vector<int>,vector<Row>> rows;

int link[934][10],N[934];
vector<int> labs(int *a,int mask){
 vector<int> seq;
 for(int i=mask;i;i&=i-1){
    int pos=__builtin_ctz(i), r=a[pos]&mask,s=pc(r)<<25;for(int j=r;j;j&=j-1)s+=1<<(3*pc(a[__builtin_ctz(j)]&mask));
    seq.push_back(s);
 }
 sort(seq.begin(),seq.end());
 return seq;
}
int count(int x){int r=0;for(int i=x;i;i&=i-1)r+=pc(g[__builtin_ctz(i)]&x);return r/2;}
void load(){
 ifstream in("links19.txt");
 int candidates=0;
 for(int i=0;i<934;i++){
  assert(in>>n);N[i]=n;for(int j=0;j<n;j++){assert(in>>g[j]);link[i][j]=g[j];p[j]=pc(g[j]);}
  int u=(1<<n)-1;t=count(u);if(t>16||t<10)continue;
  lock_sets();
  for(int a=u;a;a=(a-1)&u){
    int x=u^a;if(!count(x)||pc(a)>8)continue;
    bool ok=true;
    for(int p=x;p;p&=p-1)if(!(g[__builtin_ctz(p)]&a))ok=false;
    for(auto r:choices)if(!(r.mask&~x)){ok=false;break;}
    if(!ok)continue;
    rows[labs(g,a)].push_back({i,a});candidates++;
  }
 }
 assert(rows.size()==398 && candidates==325124);
}
using Arr=array<int,9>;
int r[11];
map<vector<int>,set<Arr>> cache;
set<Arr> get(int mask){
 vector<int> ids;
 for(int y=mask;y;y&=y-1)ids.push_back(__builtin_ctz(y));
 int size=ids.size();
 vector<int> adj(size);
 for(int i=0;i<size;i++)for(int j=0;j<size;j++)if(r[ids[i]]>>ids[j]&1)adj[i]|=1<<j;
 if(cache.count(adj))return cache[adj];
 set<Arr>& result=cache[adj];
 auto it=rows.find(labs(r,mask));if(it==rows.end())return result;
 for(auto [id,a]:it->second){
   int *l=link[id];
   int map[11]={};
   Arr v={};v[8]=N[id]-size;
   // Try each isomorphism from the internal neighbours in W onto the
   // nominated subset of this catalogue link. Indices of W are local here.
   auto go=[&](auto&&go,int k,int rem)->void{
    if(k==size){
        int ix=0;
        for(int q=((1<<N[id])-1)^a;q;q&=q-1){
            int w=__builtin_ctz(q),mask=0;
            for(int m=0;m<k;m++)if(l[w]>>map[m]&1)mask|=1<<m;
            v[ix++]=mask;
        }
        assert(ix==v[8]);
        sort(v.begin(),v.begin()+ix);
        result.insert(v);return;
      }
    for(int i=rem;i;i&=i-1){
      int y=__builtin_ctz(i);
      if(pc(l[y]&a)!=pc(adj[k]))continue;
      bool ok=true;
      for(int j=0;j<k;j++)if((l[y]>>map[j]&1)!=(adj[k]>>j&1)){ok=false;break;}
      if(!ok)continue;
      map[k]=y;

      go(go,k+1,rem^(1<<y));
    }
   };
   go(go,0,a);
 }
 return result;
}
int main(int argc,char **argv){
 assert(argc==2);
 load();
 ifstream in(argv[1]);
 string line;
 U c;
 int failed_count=0;
 while(getline(in,line)){
  istringstream input(line);
  assert(input>>c);
  vector<int> required;
  int target;
  while(input>>target)required.push_back(target);
  assert(input.eof());
  int cap=92-2*__builtin_popcountll(c);
  fill(r,r+11,0);
  for(int j=1;j<=10;j++)for(int i=0;i<j;i++)if(c>>(j*(j-1)/2+i)&1)r[j]|=1<<i,r[i]|=1<<j;
  vector<Arr> opts[11];
  for(int i=0;i<11;i++){
    if(pc(r[i])>8||pc(r[i])<2)break;
    auto z=get(r[i]);if(z.empty())break;
    for(auto a:z){
      for(int k=0;k<a[8];k++){
        int x=0;
        for(int h=r[i],j=0;h;h&=h-1,j++)if(a[k]>>j&1)x|=h&-h;
        a[k]=x;
      }
      opts[i].push_back(a);
    }
  }
  // The owner belongs to X. A nonempty W row has no isolated
  // position and cannot contain a triangle.
  vector<int> owners;
  for(int mask=1;mask<2048;mask++){
    if(pc(mask)>7||pc(mask)<2)continue;
    bool ok=true;
    for(int x=mask;x&&ok;x&=x-1){
      int i=__builtin_ctz(x);
      if(!(r[i]&mask))ok=false;
      for(int y=r[i]&mask;y;y&=y-1)if(mask&r[i]&r[__builtin_ctz(y)])ok=false;
    }
    if(ok)owners.push_back(mask);
  }
  bool failed=false;
  // A genuine owner through i fills one of its slots.
  for(int i=0;i<11;i++){
     int lower=0;
     vector<int>todo;for(int f:required)if(f>>i&1)todo.push_back(f);
     int best=1;
     for(int m:owners){
       int score=0;for(int f:todo)if(!(f&~m))score++;
       best=max(best,score);
     }
     lower=(todo.size()+best-1)/best;
     vector<Arr> kept;
     for(auto t:opts[i])if(t[8]>=lower)kept.push_back(t);
     opts[i]=move(kept);
     if(opts[i].empty()){failed=true;break;}
  }
  if(failed){failed_count++;continue;}
  while(1){
    // Propagate both ways between owner rows and projected links.
    // Across internal edges match the number of common owners.
    bool changed=false;
    bool exist[11][2048]={}, offer[11][2048]={};
    int least[11],floor=0;
    for(int i=0;i<11;i++){
       least[i]=100;
       for(auto&a:opts[i])least[i]=min(least[i],a[8]);
       floor+=least[i];
    }
    if(floor>cap){failed=true;break;}
    for(int mask:owners)
      for(int x=mask;x;x&=x-1){int i=__builtin_ctz(x);exist[i][r[i]&mask]=true;}
    int can[11][11]={};
    for(int i=0;i<11;i++)for(auto &a:opts[i]){
      for(int y=r[i];y;y&=y-1){
        int j=__builtin_ctz(y),cnt=0;
        for(int k=0;k<a[8];k++)cnt+=a[k]>>j&1;
        can[i][j]|=1<<cnt;
      }
    }
    for(int i=0;i<11;i++){
      int k=0;
      for(auto a:opts[i]){
        if(floor+a[8]-least[i]>cap)continue;
        bool good=true;
        for(int h=0;h<a[8];h++)if(!exist[i][a[h]]){good=false;break;}
        if(!good)continue;
        for(int y=r[i];y;y&=y-1){
          int j=__builtin_ctz(y),cnt=0;
          for(int h=0;h<a[8];h++)cnt+=a[h]>>j&1;
          if(!(can[j][i]>>cnt&1)){good=false;break;}
        }
        if(!good)continue;
        for(int f:required)if(f>>i&1){
          bool any=false;
          for(int h=0;h<a[8];h++)if(!(f&r[i]&~a[h]))any=true;
          if(!any){good=false;break;}
        }
        if(good){
            opts[i][k++]=a;
            for(int h=0;h<a[8];h++)offer[i][a[h]]=true;
        }
      }
      if(k!=int(opts[i].size()))changed=true;
      opts[i].resize(k);
    }
    int n=0;for(int m:owners){
      bool own=true;
      for(int x=m;x;x&=x-1){int i=__builtin_ctz(x);if(!offer[i][r[i]&m])own=false;}
      if(own)owners[n++]=m;
    }
    if(n!=int(owners.size()))changed=true;
    owners.resize(n);
    for(int f:required){
      bool any=false;for(int row:owners)if(!(f&~row))any=true;
      if(!any)failed=true;
    }
    if(failed||!changed)break;
  }
  if(!failed){
    cerr<<"Unsupported exclusion at graph "<<c<<"\n";
    return 1;
  }
  failed_count++;
 }
 assert(in.eof()&&failed_count==641);
 cout<<"All "<<failed_count<<" eleven-position cases excluded at excess <= 4\n";
}
