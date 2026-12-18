#define TRANSFER_LIB
#include "transfer.cpp"
#ifdef NINE7
constexpr int D=7;
#else
constexpr int D=8;
#endif
using B8=array<int,D>;
using Pair8=array<int,2>;
using Link8=array<int,D+2>;
bool compatible[6][3][6][3];
map<Key,int> owners;
map<B8,vector<Link8>> catalogue;
map<B8,vector<Pair8>> memo;
int label8(int i,const B8& b){
 int z=0;
 for(int p=b[i];p;p&=p-1)z+=1<<(4*pc(b[lo(p)]));
 return z;
}
B8 labels(const B8& b){
 B8 s{};for(int i=0;i<D;i++)s[i]=label8(i,b);
 return s;
}
B8 sorted8(B8 b){sort(b.begin(),b.end());return b;}
void load8(char* path){
 ifstream f(path);
 int tag;
 while(f>>tag){
   if(tag==0){
     int p,r,q,s;assert(f>>p>>r>>q>>s);
     compatible[p][r][q][s]=true;
   }else if(tag==1){
     int k,p,m;Key z{};assert(f>>k>>p>>m>>z[0]>>z[1]);
     for(int i=0;i<z[0];i++)assert(f>>z[2+i]);
     // p is determined by row size and weight.
     assert(p==7+k-z[0]);owners[z]|=bit(3*m+k);
   }else{
     assert(tag==2);Link8 g{};for(int &r:g)assert(f>>r);
     B8 b{};copy_n(g.begin(),D,b.begin());
     catalogue[sorted8(labels(b))].push_back(g);
   }
 }
 assert(catalogue.size()>10);
 ifstream g("../order67_exclude45/residual11_exc.txt");ll t;string q;
 while(g>>q>>t)base.insert(signature(graph(t),11));assert(base.size()>100);
}
void match8(const Link8 &g,const B8 &b,const B8 &options,int i,int used,int u,int v,B8 &image,set<Pair8> &out){
 if(i==D){out.insert({min(u,v),max(u,v)});return;}
 for(int p=options[i]&~used;p;p&=p-1){
   int j=lo(p);bool yes=true;
   for(int h=0;h<i;h++)if(((g[i]>>h)^(b[j]>>image[h]))&1){yes=false;break;}
   if(!yes)continue;
   image[i]=j;
   match8(g,b,options,i+1,used|bit(j),u|(((g[D]>>i)&1)<<j),v|(((g[D+1]>>i)&1)<<j),image,out);
 }
}
const vector<Pair8>& forms(const B8 &b){
 auto [it,fresh]=memo.try_emplace(b);
 if(!fresh)return it->second;
 B8 z=labels(b);set<Pair8> out;
 for(auto &g:catalogue[sorted8(z)]){
    B8 y{},opt{},image{};copy_n(g.begin(),D,y.begin());
    auto lab=labels(y);
    for(int i=0;i<D;i++)for(int j=0;j<D;j++)if(lab[i]==z[j])opt[i]|=bit(j);
    match8(g,b,opt,0,0,0,0,image,out);
 }
 it->second.assign(out.begin(),out.end());return it->second;
}
int seen8[4096],row8[4096],epoch;
int row(int x,int m,bool required){
 if(seen8[m]!=epoch){
   seen8[m]=epoch;row8[m]=0;
#ifdef EIGHT35
   constexpr int maxrow=7;
#else
   constexpr int maxrow=14-D;
#endif
   if(pc(m)>=3&&pc(m)<=maxrow&&tf(a,m)&&(!required||!peel(a,m^bit(x)))){
      auto it=owners.find(key(a,m,x));
      if(it!=owners.end())row8[m]=it->second;
   }
 }
 return row8[m];
}
int stage[4];
bool corner(int x){
 epoch++;int Y=full^(bit(x)|a[x]),idx=0,edges=0;B8 b{},pos{};
 for(int h=a[x];h;h&=h-1)pos[idx++]=lo(h);
 assert(idx==D);
 for(int i=0;i<D;i++)for(int j=0;j<D;j++)if(a[pos[i]]&bit(pos[j]))b[i]|=bit(j),edges++;
 bool required=!base.count(signature(a,x));
 memset(directState[x],0,sizeof directState[x]);
 int status=0;
 for(auto [l,r]:forms(b)){
   int u=bit(x),v=bit(x),tx=edges/2+pc(l)+pc(r)+1;
   for(int h=l;h;h&=h-1)u|=bit(pos[lo(h)]);
   for(int h=r;h;h&=h-1)v|=bit(pos[lo(h)]);
   for(int i=Y;;i=(i-1)&Y){
     int m=u|i,o=row(x,m,required);
     if(o)for(int j=Y;;j=(j-1)&Y){
       int n=v|j,k=3*pc(i&j);
       if(indep(a,i&j)){
         int t=row(x,n,required);
         for(int p=(o>>k)&7;p;p&=p-1)for(int q=(t>>k)&7;q;q&=q-1){
#ifndef EIGHT35
           int h=lo(p)+lo(q);
           if(D==8&&(h>2||(h==2&&tx!=20)||(h==0&&tx>16)))continue;
#endif
           if(!compatible[7+lo(p)-pc(m)][lo(p)][7+lo(q)-pc(n)][lo(q)])continue;
           status=max(status,1);
           if(!testDirect(x,m))continue;
           status=2;
           if(testDirect(x,n)){stage[3]++;return true;}
         }
       }
       if(!j)break;
     }
     if(!i)break;
   }
 }
 stage[status]++;return false;
}
#ifndef CORNER_LIB
int main(int argc,char **argv){
 assert(argc==3);load8(argv[1]);budget=atoi(argv[2]);
 int e,N=0,ok=0;
 while(cin>>e){
#ifdef EIGHT35
   assert(28<=e&&e<=36);
#else
   assert(e==36);
#endif
   for(int i=0;i<12;i++)assert(cin>>a[i]);
   N++;bool yes=true;assert(pc(a[11])==D);
   for(int i=11;i>=0;i--)if(pc(a[i])==D&&!corner(i)){yes=false;break;}
   if(yes){ok++;cout<<e;for(int i=0;i<12;i++)cout<<" "<<a[i];cout<<"\n";}
 }
 cerr<<N<<" "<<stage[0]<<" "<<stage[1]<<" "<<stage[2]<<" "<<ok<<"\n";
}
#endif
