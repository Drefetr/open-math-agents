// Adapted from order67_exclude43/states35.cpp via adapt39.py. No branching.
#include<bits/stdc++.h>
using namespace std;
using W=uint64_t;
using G=vector<int>;
int bit(int i){return 1<<i;}
W one(int i){return W(1)<<i;}
int pc(int x){return __builtin_popcount(x);}
G bits(int m){
 G z;for(;m;m&=m-1)z.push_back(__builtin_ctz(m));return z;
}
int compress(int m,int mask){
 int j=0,v=0;for(;mask;mask&=mask-1,j++)if(m&(mask&-mask))v|=bit(j);return v;
}
G L[68];set<int> masks[68][9];
int opp,ten;int S[9],n[9],k[9][9],star[9],D;
G base;
int layout_id;struct Box{int id;bool live=true;};
// Fix a reverse layout, the colours away from x,y in the root
// and the base of x without y. F gives the partial x words.
// could marks y words for which some x word admits a colour on xy.
// row points from available y words to their full single-star states.
struct Group{
 int off=0;W F=0,could=0;vector<pair<int,int>> row;
 W allowed(W &seen,const vector<Box>&states)const{
    seen=0;for(auto [id,j]:row)if(states[id].live)seen|=one(j);
    return ~could|seen;
 }
};
struct Side{
 vector<Group> groups;
 map<int,map<W,vector<W>>> dict;
 // Index all opposite groups, keeping the largest allowances at fixed F.
 void collect(const vector<Box>&states,int a,int c,int b){
    dict.clear();
    vector<array<int,64>>perms;
    auto J=bits(bit(b)-1);
    do{
       array<int,64>p;
       for(int i=0;i<bit(b);i++){p[i]=0;for(int j=0;j<b;j++)if(i>>j&1)p[i]|=bit(J[j]);}
       perms.push_back(p);
    }while(next_permutation(J.begin(),J.end()));
    auto permute=[](W v,int a,const auto &p){
       W r=0;for(;v;v&=v-1){int j=__builtin_ctzll(v);r|=one((j%bit(a))+(p[j>>a]<<a));}return r;
    };
    for(auto&g:groups){
       W seen;W h=g.allowed(seen,states);
       if(!seen)continue;
       for(auto&p:perms){
          W f=permute(g.F,a,p),ok=~permute(~h,c,p);
          auto &z=dict[g.off][f];
          bool add=true;for(auto u:z)if(!(ok&~u)){add=false;break;}
          if(add){z.erase(remove_if(z.begin(),z.end(),[&](W t){return !(t&~ok);}),z.end());z.push_back(ok);}
       }
    }
 }
 // The opposite side has to accept our whole family and vice versa.
 int prune(vector<Box>&states,const Side&rev){
    int cnt=0;map<tuple<int,W,W>,W>memo;
    for(auto&g:groups){
       W seen;W h=g.allowed(seen,states);
       if(!seen)continue;
       auto [it,fresh]=memo.emplace(make_tuple(g.off,g.F,h),0);
       if(fresh){
          if(rev.dict.count(g.off))for(auto&[f,z]:rev.dict.at(g.off))if(!(f&~h))for(auto u:z)if(!(g.F&~u)){it->second|=f;break;}
       }
       for(auto [id,j]:g.row)if(states[id].live&&!(it->second&one(j)))states[id].live=false,cnt++;
    }
    return cnt;
 }
};
Side T[9][9][4];vector<Box> B[9];

void layout(int x,G g,int m){
   int d=g.size();
   G adj=bits(S[x]);
   assert(m==adj.size()&&d<=8);
   vector<pair<int,int>> E;
   int J[4]={},EJ[4]={};
   for(int i=0;i<d;i++)for(int j=0;j<i;j++)if(g[i]&bit(j)){
      if(j<m){assert(i>=m);J[j]|=bit(i);EJ[j]|=bit(E.size());}
      E.emplace_back(i,j);
   }
   map<int,G> colors;
   for(int z:base){
      int w=0;for(int j=0;j<m;j++)if(z&bit(k[x][adj[j]]))w|=bit(j);
      colors[z&~star[x]].push_back(w);
   }
   assert(m>=1&&m<=4&&E.size()<=16);
   // Split a 256-bit table of permitted spokes by its highest bit.
   using H=__uint128_t;
   H M[8]={};int last=bit(d-1);
   for(int i=0;i<d;i++)for(int j=0;j<last;j++)if(j&bit(i))M[i]|=H(1)<<j;
   H all= d==8?~H(0):(H(1)<<last)-1;
   H lo[20],hi[20],lo2[20],hi2[20];int t=0;
   for(auto [i,j]:E){
      lo[t]=M[i]|M[j];hi[t]=~(M[i]&M[j]);
      H u=M[i],v=M[j];if(i==d-1)u=all;if(j==d-1)v=all;
      lo2[t]=u|v;hi2[t]=~(u&v);t++;
   }
   int sm=bit(m)-1;
   map<pair<int,int>,int> cache[4];
   for(int r=0;r<bit(t);r++){
      H f=all,h=all;
      for(int e=0;e<t;e++)if(r>>e&1)f&=hi[e],h&=hi2[e];else f&=lo[e],h&=lo2[e];
      H p=f|h;if(!p)continue;
      for(int j=d-2;j>=m;j--)p|=p>>bit(j);
      int w=int(p)&(bit(bit(m))-1);
      for(auto &[z,A]:colors){
         int av=0;for(int a:A)av|=bit(a);
         if(w&~av)continue;
         int idx=B[x].size(); B[x].push_back({layout_id});
         for(int j=0;j<m;j++){
            if(n[adj[j]]==10||(n[x]==9&&n[adj[j]]==9))continue;int y=adj[j],b=pc(J[j]),c=pc(S[y])-1;
            assert(1<=b&&b<=3&&b+c<=6&&b+m-1<=6);
            int common=compress(r,EJ[j]);
            int slot=0,q=0;for(int v:bits(S[y]^bit(x)))slot|=(z>>k[y][v]&1)<<q++;
            int key=slot+(common<<c);
            auto &groups=T[x][y][b].groups;
            auto [it,fresh]=cache[j].emplace(make_pair(z&~star[y],r&~EJ[j]),groups.size());
            if(fresh){
               Group gr;gr.off=z&~star[y];
               H a=all,l=all;
               for(int e=0;e<t;e++)if(!(EJ[j]>>e&1)){
                   if(r>>e&1)a&=hi[e],l&=hi2[e];else a&=lo[e],l&=lo2[e];
               }
               for(int i=0;i<bit(d);i++)if((i&bit(j))==0&&((i<last?a:l)>>(i%last)&1)){
                  gr.F|=one(compress(i,(sm^bit(j))|J[j]));
                  int r=compress(i,J[j]);
                  for(int s=0;s<bit(b);s++)if(!(s&r)||(s|r)==bit(b)-1)
                     gr.could|=((one(bit(c))-1)<<(s<<c));
               }
               assert(gr.F&&(gr.could&one(key)));groups.push_back(gr);
            }
            groups[it->second].row.emplace_back(idx,key);
         }
      }
   }
}
void build(int x,int root,int removed){
 G adj=bits(S[x]);int m=adj.size();
 set<G> graphs;
 for(int i=0;i<68;i++)if(L[i].size()==n[x]){
   auto&g=L[i];
   for(int u=0;u<n[x];u++){
      G del={-1};if(removed!=-1&&(L[root][x]&bit(removed)))del=bits(g[u]);
      for(int v:del){
         G p=bits(g[u]&(v==-1?-1:~bit(v)));if(p.size()!=m)continue;
         do{
           int need=0;
           for(int j=0;j<m;j++)if(n[adj[j]]>=9)need|=bit(p[j]);
           if(!masks[i][u].count(need))continue;
           bool bad=false;
           for(int j=0;j<m;j++)if(pc(g[p[j]])>min(5,n[x]+n[adj[j]]-13))bad=true;
           if(bad|| (v!=-1 && pc(g[v])>n[x]-5))continue;
           if(opp>=0 && n[x]==8 && i!=opp)continue;
           if(opp==3 && n[x]==9){
              bool reject=false;
              for(int j=0;j<m;j++)if(n[adj[j]]==8 && pc(g[p[j]])!=3)reject=true;
              if(reject)continue;
           }
           G ext=bits((bit(n[x])-1)&~(bit(u)|g[u]));G best;
           do{
              G q=p;q.insert(q.end(),ext.begin(),ext.end());
              G h(q.size());for(int j=0;j<q.size();j++)for(int a=0;a<q.size();a++)if(g[q[j]]&bit(q[a]))h[j]|=bit(a);
              if(best.empty()||h<best)best=h;
           }while(next_permutation(ext.begin(),ext.end()));
           graphs.insert(best);
         }while(next_permutation(p.begin(),p.end()));
      }
   }
 }
 for(auto&g:graphs){layout_id++;layout(x,g,m);}
 cerr<<" x="<<x<<" graphs="<<graphs.size()<<" states="<<B[x].size()<<endl;
}
int main(){
 ifstream f("links19.txt");
 for(auto&g:L){int n;f>>n;g.resize(n);for(int &x:g)f>>x;}
 int i,d,t,h,m;
 ifstream R("marks23.txt");while(R>>i>>d>>t>>h>>m)for(int j=0;j<d;j++)masks[i][j].insert(m&(L[i][j]|bit(j)));
 int root,del;assert(cin>>root>>m>>del>>opp>>ten);D=8;
 t=0;int C=del<0?0:L[root][del];
 for(int x=0;x<D;x++){
    n[x]=8+(m>>x&1)+(ten>>x&1);S[x]=del==-1?L[root][x]:x==del?0:L[root][x]&~bit(del);
    for(int y=0;y<x;y++)if(S[x]>>y&1){star[x]|=bit(t);star[y]|=bit(t);k[x][y]=k[y][x]=t++;}
 }
 for(int c=0;c<bit(t);c++){
   int F=0;
   for(int w=0;w<256;w++){
     bool ok=true;for(int i=0;i<8;i++)for(int j=0;j<i;j++)if(S[i]>>j&1)if((w>>i&1)==(w>>j&1)&&(w>>i&1)==(c>>k[i][j]&1))ok=false;
     if(ok)F|=bit(compress(w,C));
   }
   if(del>=0)assert(F);
   int M=bit(pc(C))-1;
   for(int a=0;a<=M;a++){
      bool ok=true;for(int b:bits(F))if(!(a&b)||(a|b)==M)ok=false;
      if(ok){base.push_back(c);break;}
   }
 }
 cerr<<"base="<<base.size()<<endl;
 for(int x=0;x<D;x++)if(n[x]==9&&!(S[x]&~m))n[x]=10;
 for(int x=0;x<D;x++)if(x!=del&&n[x]!=10)build(x,root,del);

 int nodes=0;
 function<bool(int)> solve=[&](int level){
 ++nodes;
 for(;;){
    int lost=0,mn=INT_MAX;
    for(int x=0;x<D;x++)for(int y:bits(S[x]))if(n[x]!=10&&n[y]!=10)for(int b=1;b<=3;b++)T[x][y][b].collect(B[x],pc(S[x])-1,pc(S[y])-1,b);
    for(int x=0;x<D;x++)if(x!=del&&n[x]!=10){
       for(int y:bits(S[x]))if(n[x]!=10&&n[y]!=10)for(int b=1;b<=3;b++)lost+=T[x][y][b].prune(B[x],T[y][x][b]);
       int cnt=0;for(auto &s:B[x])cnt+=s.live;mn=min(mn,cnt);cerr<<cnt<<" ";
    }
    cerr<<endl;

    if(!mn)return false;
    if(!lost)break;
 }

 return true;
 };
 assert(!solve(0));
}
