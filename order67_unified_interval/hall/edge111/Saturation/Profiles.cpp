// Adapted from inactive_recurrence/closure43/RestoreOne.cpp at 95cc41ee344d.
// Emit all order-eight base profiles surviving the lowered restoration target.
#include <algorithm>
#include <array>
#include <map>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <tuple>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
namespace {
int firstBase=1,lastBase=1348;
int pc(int x) { return __builtin_popcount(unsigned(x)); }
int adj[11]{},bare;
long long seen[12]{}, visited[12][10]{};


bool independent(int x) {
    for(int q=x;q;q&=q-1) if(adj[__builtin_ctz(unsigned(q))]&x) return false;
    return true;
}
bool triangleFree(int x) {
    if(bare && (x&3)==3)return false;
    for(int q=x;q;q&=q-1) {
        int i=__builtin_ctz(unsigned(q));
        if(!independent(adj[i]&x)) return false;
    }
    return true;
}
// Representatives are a speed optimisation only. Reject a duplicate
// only after checking an explicit adjacency preserving permutation.
map<vector<int>,vector<array<int,11>>> reps;
long long classes[12];
bool fresh(int n) {
    vector<int> key;
    for(int i=0;i<n;i++){
        int tri=0;
        for(int j=0;j<n;j++)if(adj[i]>>j&1)tri+=pc(adj[i]&adj[j]);
        key.push_back(10000*(bare&&i<2)+100*pc(adj[i])+tri);
    }
    sort(key.begin(),key.end());
    for(const auto& saved:reps[key]){
        int perm[11]{};
        auto match=[&](auto&& self,int i,int used)->bool {
            if(i==n)return true;
            for(int j=0;j<n;j++)if(!(used>>j&1)&&pc(adj[i])==pc(saved[j])){
                if(bare&&((i<2)!=(j<2)))continue;
                bool ok=true;
                for(int k=0;k<i;k++)if((adj[i]>>k^saved[j]>>perm[k])&1){ok=false;break;}
                if(!ok)continue;
                perm[i]=j;
                if(self(self,i+1,used|(1<<j)))return true;
            }
            return false;
        };
        if(match(match,0,0))return false;
    }
    array<int,11> row{};
    copy_n(adj,n,row.begin());
    reps[key].push_back(row);
    classes[n]++;
    return true;
}

int amount[12][8]{}, permits[12][8]{};

using Open=bitset<512>;
struct Group{
    vector<int> rows;

    int cost;
};
void residual(int n,const vector<int>& sets) {
    if(!fresh(n))return;
    if(bare && (classes[n]<firstBase || classes[n]>lastBase))return;
    if(classes[n]%100==0)cerr<<bare<<" "<<classes[n]<<endl;
    int N=1<<n;
    vector<bool> ind(N);
    for(int s=0;s<N;s++)ind[s]=independent(s);
    vector<int> bysize[6];
    for(int x:sets)bysize[pc(x)].push_back(x);
    vector<array<Open,6>> missed(N);
    for(int t=0;t<=5;t++) {
        assert(bysize[t].size()<=512);
        for(int x:sets)for(int i=0;i<int(bysize[t].size());i++)
            if(ind[x&bysize[t][i]])missed[x][t].set(i);
    }
    vector<Group> groups[7];
    auto extend=[&](auto &&self,Group& prev,int start)->void {
        int g=prev.rows.size()+1;
        for(int j=start;j<int(sets.size());++j){
            int u=sets[j];
            bool ok=true;
            for(int s=0;s<(1<<(g-1));s++){
                if(s==0)continue;
                int t=6-pc(s);
                Open open=missed[u][t];
                for(int k=0;k<g-1;k++)if(s>>k&1)open&=missed[prev.rows[k]][t];
                if(open.any()){ok=false;break;}
            }
            if(!ok)continue;
            Group cur=prev;
            cur.cost+=pc(u);
            cur.rows.push_back(u);

            groups[g].push_back(cur);
            assert(g<6);
            self(self,cur,j);
        }
    };
    Group base{};

    extend(extend,base,0);
    for(int i=2;i<=6;i++){
        amount[n][i]+=groups[i].size();
        permits[n][i]+=groups[i].size()>0;
    }
    assert(groups[4].empty());
    if(n>=9)assert(groups[3].empty());
    if(n==10){assert(groups[2].empty());return;}
    const int cap=12;
    vector<array<Open,6>> avoided(N);
    for(int t=0;t<=5;t++)for(int x=0;x<N;x++)
       for(int i=0;i<int(bysize[t].size());i++)if(!(bysize[t][i]&x))avoided[x][t].set(i);
    auto compatible=[&](const Group& a,const Group& b){
       int g=a.rows.size(),h=b.rows.size();
       for(int s=1;s<(1<<g);s++)for(int u=1;u<(1<<h);u++){
           int t=8-pc(s)-pc(u);
           if(t>4)continue;
           Open common;
           common.set();
           int cover=0;
           for(int i=0;i<g;i++)if(s>>i&1){
              int x=a.rows[i];
              common&=missed[x][t];
              for(int j=0;j<h;j++)if(u>>j&1){
                int y=b.rows[j];if(ind[x&y])cover|=x&y;
              }
           }
           for(int j=0;j<h;j++)if(u>>j&1)common&=missed[b.rows[j]][t];
           if((common&avoided[cover][t]).any())return false;
       }
       return true;
    };
    int deg[11],hits[11];
    // At degree 12 the sum of neighbours' internal excesses is at most 4.
    // Consider each possible subset X of degree-twelve positions in Z.
    int budget=0;
    for(int X=0;X<N;X++){
        int top=11*n+pc(X),loss=0;
        for(int i=0;i<n;i++)if(X>>i&1){
            int a=pc(adj[i]&X);
            if(a>1){loss=top;break;}
            loss=max(loss,3*pc(adj[i])+a-4);
        }
        budget=max(budget,top-loss);
    }
    for(int i=0;i<n;i++){
        deg[i]=hits[i]=pc(adj[i]);
        budget-=deg[i];
    }
    auto add=[&](const Group& a,int direction){
        bool ok=true;
        for(int i=0;i<n;i++){
            int m=0;
            for(int x:a.rows)m+=(x>>i)&1;
            deg[i]+=direction*m;
            hits[i]+=direction*max(0,m-1);
            if(deg[i]>cap||hits[i]>5)ok=false;
        }
        return ok;
    };
    for(int g=2;g<=3;g++)sort(groups[g].begin(),groups[g].end(),[](const Group& a,const Group& b){return tie(a.cost,a.rows)<tie(b.cost,b.rows);});
    using Index=vector<int>;
    Index all[4];
    for(int g=2;g<=3;g++)for(int i=0;i<int(groups[g].size());i++)all[g].push_back(i);
    vector<Group> picked;
    vector<vector<signed char>> memo(groups[2].size());
    auto testPair=[&](int i,int j){
      auto &row=memo[i];
      if(row.empty())row.resize(groups[2].size());
      if(!row[j])row[j]=compatible(groups[2][i],groups[2][j])?1:-1;
      return row[j]>0;
    }; auto dfs=[&](auto &&self,int k3,int k2,int left,const Index& tr,const Index& pa)->void{
        int depth=2*k3+k2;

        for(int x=0;x<n;x++) if(deg[x]==12){
            int fee=0;
            for(int y=0;y<n;y++)if((adj[x]>>y)&1)fee+=max(0,deg[y]-8);
            if(fee>4)return;
        }
        for(int i=0;i<8;i++)if(deg[i]>=9){
 int m=0;for(int j=0;j<8;j++)if(adj[i]>>j&1)m+=max(0,deg[j]-8);
 if(m>(deg[i]==9?13:deg[i]==10?12:deg[i]==11?10:4))return;
}
visited[n][depth]++;

if(!depth){
 cout<<"R "<<bare;
 for(int i=0;i<n;i++)cout<<" "<<adj[i];
 for(auto a:picked){cout<<" /";for(int x:a.rows)cout<<" "<<x;}
 cout<<endl;return;
}
        int g=k3?3:2;
        for(int i:g==3?tr:pa){
            Group& a=groups[g][i];
            if(k3*a.cost>left||(k3==0&&k2*a.cost>left))break;
            if(k2&&(pa.empty()||k3*a.cost+k2*groups[2][pa[0]].cost>left))break;
            if(!k3 && k2>1 && !testPair(i,i) && (i+1==int(groups[2].size())||a.cost+(k2-1)*groups[2][i+1].cost>left))break;
            if(add(a,1)){
                if(depth>1 && left-a.cost < (k3?k3-1:k2-1)*a.cost + (k3?k2*groups[2][pa[0]].cost:0)){add(a,-1); break;}
Index tr2,pa2;
                if(!k3 && k2>1){
                    int single=0,doubles=0;
                    for(int x=0;x<n;x++){
                        if(deg[x]>=12)single|=1<<x;
                        if(deg[x]>=11||hits[x]>=5)doubles|=1<<x;
                    }
                    for(auto it=lower_bound(pa.begin(),pa.end(),i);it!=pa.end();++it){
                        int j=*it;
                        const auto& b=groups[2][j];
                        if(b.cost>left-a.cost-(k2-2)*a.cost)break;
                        auto x=b.rows[0],y=b.rows[1];
                        if(((x|y)&single)||((x&y)&doubles))continue;
                        if(!testPair(i,j))continue;
                        if(pa2.empty() && (k2-1)*b.cost>left-a.cost)break;
                        pa2.push_back(j);
                    }
                }
                if(k3>1)for(int j:tr)if(j>=i&&compatible(a,groups[3][j]))tr2.push_back(j);
                if(k3&&depth>=2&&k2&&(k3<=1||!tr2.empty()))for(int j:pa)if((k3||j>=i)&&groups[2][j].cost<=left-a.cost-(k3?(k3-1)*a.cost:0)-(k2-1-(k3?0:1))*(k3?groups[2][pa[0]].cost:a.cost)&&(k3?compatible(a,groups[2][j]):testPair(i,j)))pa2.push_back(j);
                if((k3||k2==1||!pa2.empty())){picked.push_back(a);self(self,k3-(g==3),k2-(g==2),left-a.cost,tr2,pa2);picked.pop_back();}
            }
            add(a,-1);
        }
    };
    int target=7+bare;
    // More triples can be reduced by retaining two or fewer vertices in some.
    for(int k3=0;k3<=target/2;k3++)if(target-k3<=8)
        dfs(dfs,k3,target-2*k3,budget,all[3],all[2]);
}
void enumerate(int n,const vector<int>& sets) {
    seen[n]++;
    assert(n<10+bare);
    if(n==8){residual(n,sets);return;}
    if(!fresh(n))return; // Future extensions depend only on this labelled graph up to isomorphism.
    vector<int> bigger;
    for(int neighbors=0;neighbors<(1<<n);neighbors++) {
        int d=pc(neighbors);
        bool ok=true;
        for(int i=2*bare;i<n;i++)if(pc(adj[i])+((neighbors>>i)&1)>d) {ok=false;break;}
        if(!ok || !triangleFree(neighbors))continue;
        bigger=sets;
        for(int s:sets)if(independent(neighbors&s)) {
            if(pc(s)==5) {ok=false;break;}
            bigger.push_back(s|(1<<n));
        }
        if(!ok)continue;
        adj[n]=neighbors;
        for(int i=0;i<n;i++)if(neighbors>>i&1)adj[i]|=1<<n;
        enumerate(n+1,bigger);
        for(int i=0;i<n;i++)adj[i]&=~(1<<n);
        adj[n]=0;
    }
}
}


int main(int argc,char**argv){if(argc==3){firstBase=atoi(argv[1]);lastBase=atoi(argv[2]);}
    for(bare=0;bare<=1;bare++){
        reps.clear();
        if(!bare)enumerate(0,{0});
        else{adj[0]=2;adj[1]=1;enumerate(2,{0,1,2});adj[0]=adj[1]=0;}
        for(int n=8;n==8;n++){
            cout<<"bare "<<bare<<" size "<<n<<" classes "<<classes[n]<<" groups";
            for(int j=2;j<=4;j++)cout<<" "<<amount[n][j]<<"/"<<permits[n][j];
            cout<<" residual excess visits";
            for(int j=9;j>=0;j--)cout<<" "<<visited[n][j];
            cout<<endl;
            classes[n]=0;
            for(auto &c:visited[n])c=0;
            for(auto &c:amount[n])c=0;
            for(auto &c:permits[n])c=0;
        }
    }
}
