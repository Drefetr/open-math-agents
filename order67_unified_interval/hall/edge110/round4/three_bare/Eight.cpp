// Refines the three-bare-edge cases in RestoreExtra.cpp. See Eight.md.
#include <algorithm>
#include <array>
#include <map>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
namespace {
int pc(int x) { return __builtin_popcount(unsigned(x)); }
int adj[13]{},bare,rim,forbid[13]{};
long long seen[13]{}, visited[13][11]{};

bool independent(int x) {
    for(int q=x;q;q&=q-1) if(adj[__builtin_ctz(unsigned(q))]&x) return false;
    return true;
}
bool triangleFree(int x) {
    for(int i=0;i<rim;i++)if((x>>i&1)&&(x&forbid[i]))return false;
    for(int q=x;q;q&=q-1) {
        int i=__builtin_ctz(unsigned(q));
        if(!independent(adj[i]&x)) return false;
    }
    return true;
}
// Representatives are a speed optimisation only. Reject a duplicate
// only after checking an explicit adjacency preserving permutation.
map<vector<int>,vector<array<int,13>>> reps;
long long classes[13];
bool fresh(int n) {
    vector<int> key;
    for(int i=0;i<n;i++){
        int tri=0;
        for(int j=0;j<n;j++)if(adj[i]>>j&1)tri+=pc(adj[i]&adj[j]);
        key.push_back(10000*pc(forbid[i])+100*pc(adj[i])+tri);
    }
    sort(key.begin(),key.end());
    for(const auto& saved:reps[key]){
        int perm[13]{};
        auto match=[&](auto&& self,int i,int used)->bool {
            if(i==n)return true;
            for(int j=0;j<n;j++)if(!(used>>j&1)&&pc(adj[i])==pc(saved[j])){
                if(pc(forbid[i])!=pc(forbid[j]))continue;
                bool ok=true;
                for(int k=0;k<i;k++)if(((adj[i]>>k^saved[j]>>perm[k])|(forbid[i]>>k^forbid[j]>>perm[k]))&1){ok=false;break;}
                if(!ok)continue;
                perm[i]=j;
                if(self(self,i+1,used|(1<<j)))return true;
            }
            return false;
        };
        if(match(match,0,0))return false;
    }
    array<int,13> row{};
    copy_n(adj,n,row.begin());
    reps[key].push_back(row);
    classes[n]++;
    return true;
}
long long amount[12][8]{}, permits[12][8]{};
int sizeF;
int targetAt(int n){return n==8 ? 9 : 7;}
using Open=bitset<512>;
struct Group{
    vector<int> rows;

    int cost;
};
void residual(int n,const vector<int>& sets) {
    if(!fresh(n))return;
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
    vector<vector<signed char>> memo(groups[2].size());
    auto testPair=[&](int i,int j){
       auto& row=memo[i];
       if(row.empty())row.resize(groups[2].size());
       if(!row[j])row[j]=compatible(groups[2][i],groups[2][j])?1:-1;
       return row[j]>0;
    };
    auto dfs=[&](auto &&self,int k3,int k2,int left,const Index& tr,const Index& pa)->void{
        int depth=2*k3+k2;

        for(int x=0;x<n;x++) if(deg[x]>=8){
            int fee=0;
            for(int y=0;y<n;y++)if((adj[x]>>y)&1)fee+=max(0,deg[y]-8);
            int lim[]={14,13,12,10,4};if(fee>lim[deg[x]-8])return;
        }
        visited[n][depth]++;
        assert(depth>0);
        int g=k3?3:2;
        for(int i:g==3?tr:pa){
            Group& a=groups[g][i];
            if(k3*a.cost>left||(k3==0&&k2*a.cost>left))break;
            if(k2&&k3&&(pa.empty()||k3*a.cost+k2*groups[2][pa[0]].cost>left))break;
            if(add(a,1)){
                Index tr2,pa2;
                if(k3>1)for(int j:tr)if(j>=i&&compatible(a,groups[3][j]))tr2.push_back(j);
                if(k2&&(k3||k2>1)&&(k3<=1||!tr2.empty())){
                   int forbidOne=0,forbidTwo=0;
                   for(int x=0;x<n;x++){
                       if(deg[x]>=12)forbidOne|=1<<x;
                       if(deg[x]>=11||hits[x]>=5)forbidTwo|=1<<x;
                   }
                   for(auto it=k3?pa.begin():lower_bound(pa.begin(),pa.end(),i);it!=pa.end();++it){
                       int j=*it;
                       auto& b=groups[2][j];
                       if(!k3 && b.cost>left-a.cost-(k2-2)*a.cost)break;
                       if(!k3 && pa2.empty()&&(k2-1)*b.cost>left-a.cost)break;
                       if(((b.rows[0]|b.rows[1])&forbidOne) || ((b.rows[0]&b.rows[1])&forbidTwo))continue;
                       if(k3?compatible(a,b):testPair(i,j))pa2.push_back(j);
                   }
                }
                if((k3||k2==1||!pa2.empty())) self(self,k3-(g==3),k2-(g==2),left-a.cost,tr2,pa2);
            }
            add(a,-1);
        }
    };
    int target=targetAt(n);
    // Order eight tests excess nine attained using at least two triples.
    // At order nine no such restriction applies to the excess-seven test.
    for(int k3=(n==8 ? 2 : 0);k3<=target/2;k3++)if(target-k3<=8&&(n==9||!groups[3].empty()))
        dfs(dfs,k3,target-2*k3,budget,all[3],all[2]);
}
void enumerate(int n,const vector<int>& sets) {
    seen[n]++;
    assert(n<11);
    if(n==sizeF){residual(n,sets);return;} if(!fresh(n))return;
    vector<int> bigger;
    for(int neighbors=0;neighbors<(1<<n);neighbors++) {
        int d=pc(neighbors);
        bool ok=true;
        for(int i=rim;i<n;i++)if(pc(adj[i])+((neighbors>>i)&1)>d) {ok=false;break;}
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

void bases(int slot=0){
    if(slot==rim*rim){

        vector<int> sets;
        for(int x=0;x<(1<<rim);x++)if(triangleFree(x))sets.push_back(x);
        enumerate(rim,sets);
        return;
    }
    int i=slot/rim,j=slot%rim;
    bases(slot+1);
    if(i>=j || adj[i]>>j&1)return;
    if((forbid[i]&adj[j]) || (forbid[j]&adj[i]))return;
    if(!independent(adj[i]&adj[j]))return;
    adj[i]|=1<<j;adj[j]|=1<<i;
    bases(slot+1);
    adj[i]&=~(1<<j);adj[j]&=~(1<<i);
}
int main(){
    for (sizeF=9;sizeF>=8;--sizeF) for(int kind=0;kind<4;kind++) {
        bare=3;
        rim=kind==0?4:3+kind;
        for(auto& x:amount) for(auto& y:x)y=0;
        reps.clear();
        for(int i=0;i<13;i++){
            adj[i]=forbid[i]=0;
            classes[i]=0;
            seen[i]=0;
            for(auto& j:visited[i])j=0;
        }
        auto mark=[](int i,int j){forbid[i]|=1<<j;forbid[j]|=1<<i;};
        mark(0,1);
        if(kind==0) {mark(0,2);mark(0,3);}
        if(kind==1) {mark(1,2);mark(2,3);}
        if(kind==2) {mark(0,2);mark(3,4);}
        if(kind==3) {mark(2,3);mark(4,5);}
        for(int i=0;i<rim;i++)adj[i]=forbid[i];
        bases();
        {
            int n=sizeF;
            cout<<"kind "<<kind<<" bare "<<bare<<" size "<<n<<" bases "<<classes[n]
                <<" pairs "<<amount[n][2]<<" triples "<<amount[n][3]<<" visits";
            for(int j=targetAt(n);j>=0;--j)cout<<" "<<visited[n][j];
            cout<<endl;
        }
    }
}
