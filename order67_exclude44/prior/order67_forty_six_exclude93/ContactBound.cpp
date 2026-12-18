// g++ -O3 -std=c++17 -fopenmp ContactBound.cpp -o check
#include <algorithm>
#include <fstream>
#include <iostream>
#include <iterator>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using V = vector<int>;
int pc(int x) {return __builtin_popcount(x);}
int bit(int x) {return __builtin_ctz(x);}
void require(bool ok) {if(!ok) throw runtime_error("failed check");}

struct Check {
    int n,h,all;
    V g,alpha,capacity,candidates,partial;
    vector<V> patterns,edges;
    Check(string line,int order,int bound):n(order),h(bound),all((1<<n)-1),
            g(n),alpha(1<<n),capacity(n) {
        require(line.at(0)==63+n);
        int p=0;
        for(int i=0;i<n;i++) for(int j=0;j<i;j++,p++)
            if(((line.at(1+p/6)-63)>>(5-p%6))&1) {
                g[i]|=1<<j; g[j]|=1<<i;
            }
        // alpha[m] is the independence number after deleting m.
        for(int m=all-1;m>=0;m--) {
            int i=bit(all^m), k=m|(1<<i);
            alpha[m]=max(alpha[k],1+alpha[k|g[i]]);
        }
        require(alpha[0]<=h);
        for(int i=0;i<n;i++) {
            require(alpha[all^g[i]]==pc(g[i]));
            capacity[i]=h+1-pc(g[i]);
        }
    }
    void extend(int r,int first) {
        int k=partial.size();
        if(k==r) {patterns.push_back(partial);return;}
        for(int i=first;i<(int)candidates.size();i++) {
            int m=candidates[i]; bool ok=true;
            for(int b=m;b;b&=b-1) if(!capacity[bit(b)]) {ok=false;break;}
            if(!ok) continue;
            // Check independent sets using the new vertex and earlier members.
            for(int a=(1<<k)-1;a;a--) {
                int mask=m;
                for(int b=a;b;b&=b-1) mask|=partial[bit(b)];
                if(alpha[mask]+pc(a)>h) {ok=false;break;}
            }
            if(!ok) continue;
            for(int b=m;b;b&=b-1) capacity[bit(b)]--;
            partial.push_back(m); extend(r,i); partial.pop_back();
            for(int b=m;b;b&=b-1) capacity[bit(b)]++;
        }
    }
    vector<V> groups(int r) {
        candidates.clear(); patterns.clear();
        int lower=n+r-(h==3?9:h==4?14:18);
        for(int m=0;m<=all;m++)
            if(pc(m)>=lower && alpha[all^m]==pc(m)) candidates.push_back(m);
        extend(r,0);
        return move(patterns);
    }
    bool compatible(const V&A,const V&B) const {
        // A cross edge is allowed exactly for disjoint neighbourhood masks.
        // near[i] contains B vertices forced nonadjacent to every member of i.
        int ma[32]={},mb[32]={},near[32]={};
        for(int j=1;j<(1<<B.size());j++) mb[j]=mb[j&(j-1)]|B[bit(j)];
        near[0]=(1<<B.size())-1;
        for(int i=1;i<(1<<A.size());i++) {
            int u=A[bit(i)],z=i&(i-1); ma[i]=ma[z]|u;
            int b=near[z];
            if(z) b&=near[i&-i];
            else for(int j=0;j<(int)B.size();j++) if(!(u&B[j])) b^=1<<j;
            near[i]=b;
            for(int j=b;j;j=(j-1)&b)
                if(pc(i)+pc(j)+alpha[ma[i]|mb[j]]>h+2) return false;
        }
        return true;
    }
};
struct Ck:Check{
using Check::Check;
vector<V> big;
vector<V> extra;
int N;
V path;
// For a pair of subsets that would otherwise violate independence,
// enforce an edge when exactly one candidate remains. Delete candidates
// that would form a triangle with two previously forced edges.
bool propagate(){
 using M=unsigned long long;
 M nb[50]={};
 bool changed=true;
 while(changed){
  changed=false;
  for(int i=0;i<path.size();i++)for(int j=0;j<i;j++){
   auto&A=big[path[i]];auto&B=big[path[j]];
   int ma[32]={},mb[32]={},possible[5]={};
   for(int b=1;b<1<<B.size();b++)mb[b]=mb[b&(b-1)]|B[bit(b)];
   for(int t=0;t<A.size();t++)for(int k=0;k<B.size();k++)
    if(!(A[t]&B[k])&&!(nb[5*i+t]&nb[5*j+k]))possible[t]|=1<<k;
   for(int a=1;a<1<<A.size();a++){
    ma[a]=ma[a&(a-1)]|A[bit(a)];
    for(int b=1;b<1<<B.size();b++){
     if(pc(a)+pc(b)+alpha[ma[a]|mb[b]]<=h+2)continue;
     int links=0;
     for(int m=a;m;m&=m-1)links|=(possible[bit(m)]&b)<<(5*bit(m));
     if(!links)return false;
     if(pc(links)==1){
      int x=5*i+bit(links)/5,y=5*j+bit(links)%5;
      if(nb[x]&nb[y])return false;
      if(!(nb[x]>>y&1)){
       nb[x]|=1ULL<<y; nb[y]|=1ULL<<x;changed=true;
      }
     }
    }
   }
  }
 }
 return true;
}


int minPrice;
// Select patterns in nonincreasing index order, allowing repetitions.
// Each four contributes one to H, each five contributes two.
bool dfs(const V &s,int need,int budget){
    for(int i:s){

        int left=need-(i<N?1:2);
        int rem=budget-(int)extra[i].size();
        if(rem<max(0,left)*minPrice) continue;
        bool ok=true;
        for(int b:extra[i]) if(--capacity[b]<0) ok=false;
        if(ok){
            path.push_back(i);
            if(left<=0){
                if(propagate()) return true;
            }else{
                V t;
                set_intersection(s.begin(),s.end(),edges[i].begin(),edges[i].end(),back_inserter(t));
                if(dfs(t,left,rem))return true;
            }
            path.pop_back();
        }
        for(int b:extra[i]) capacity[b]++;
    }
    return false;
}
bool test(int target){
    big=groups(4); N=big.size();
    if(h==4){
        auto five=groups(5);
        big.insert(big.end(),five.begin(),five.end());
    }
    // The earlier one-group bound allowed h+1 minus the base degree.
    // For the joint bound start at h minus the base degree.
    int budget=0;
    for(int &b:capacity) budget+=--b;
    V ids;
    edges.resize(big.size());
    minPrice=100;
    for(int i=0;i<(int)big.size();i++){
        // One unit for each contact at a base vertex after the first
        // within this group. Repetitions in price count separately.
        V price;
        int used=0;
        for(int m:big[i]){
            for(int t=used&m;t;t&=t-1) price.push_back(bit(t));
            used|=m;
        }
        extra.push_back(price);
        minPrice=min(minPrice,(int)price.size()/(i<N?1:2));
    }
    for(int i=0;i<(int)big.size();i++){
        if((int)extra[i].size()+minPrice*(target-(i<N?1:2))>budget) continue;
        ids.push_back(i);
        for(int j:ids){
            int need=target-(i<N?1:2)-(j<N?1:2);
            if((int)(extra[i].size()+extra[j].size())+minPrice*need>budget)continue;
            if(compatible(big[i],big[j]))edges[i].push_back(j);
        }
    }

    return dfs(ids,target,budget);
}
};
int main(){
 for(int n:{5,6,10,12}){
    string name=(n<10?"r34_":"r35_")+to_string(n)+".g6";
    ifstream f(name);
    vector<string> rows;string l;
    while(f>>l)rows.push_back(l);
    require(rows.size()==(n==5?9:n==6?15:n==10?313:12));
    #pragma omp parallel for schedule(dynamic)
    for(int i=0;i<(int)rows.size();i++){
        Ck c(rows[i],n,n<10?3:4);
        if(n==12){
            auto four=c.groups(4);
            for(auto&A:four)for(auto&B:four)if(c.compatible(A,B))
                for(auto&D:c.groups(3))require(!c.compatible(A,D)||!c.compatible(B,D));
        }else{
            if(c.test(n==5?10:n==6?5:8)){
                cerr<<"SURVIVOR "<<n<<" "<<i<<endl;
                require(false);
            }
        }
        #pragma omp critical
        cout<<n<<" "<<i<<" passed"<<endl;
    }
 }
}
