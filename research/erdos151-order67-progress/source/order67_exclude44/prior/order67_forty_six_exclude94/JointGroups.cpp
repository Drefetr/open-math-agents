// g++ -O3 -std=c++17 -fopenmp JointGroups.cpp -o joint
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
    int clique(const V&S) const {
        int best=0;
        for(int i:S) {
            if((int)edges[i].size()<best) continue;
            V T;
            set_intersection(S.begin(),S.end(),edges[i].begin(),edges[i].end(),back_inserter(T));
            best=max(best,1+clique(T));
        }
        return best;
    }
    int run() {
        auto four=groups(4);
        int N=four.size();
        if(!N) return 0;
        edges.resize(N); V ids;
        for(int i=0;i<N;i++) {
            require(!compatible(four[i],four[i]));
            ids.push_back(i);
            for(int j=0;j<i;j++)
                if(compatible(four[i],four[j])) edges[i].push_back(j);
        }
        int best=clique(ids);
        if(h==3) return best;
        auto five=groups(5);
        for(int i=0;i<(int)five.size();i++) {
            for(int j=0;j<=i;j++) require(!compatible(five[i],five[j]));
            V eligible;
            for(int j=0;j<N;j++) if(compatible(five[i],four[j])) eligible.push_back(j);
            best=max(best,2+clique(eligible));
        }
        return best;
    }
};
int main() {
    for(int h:{3,4,5}) {
        int n=h==3?7:h==4?11:16;
        ifstream f("r3"+to_string(h+1)+"_"+to_string(n)+".g6");
        vector<string> rows; string line;
        while(f>>line) rows.push_back(line);
        require(rows.size()==(h==3?9:h==4?105:2576));
        V out(rows.size());
        #pragma omp parallel for schedule(dynamic)
        for(int i=0;i<(int)rows.size();i++) {
            out[i]=Check(rows[i],n,h).run();
            if(out[i]>4) {
                #pragma omp critical
                cerr<<"large "<<n<<" "<<i<<" "<<out[i]<<endl;
            }
        }
        for(int i=0;i<(int)rows.size();i++) cout<<n<<" "<<i<<" "<<out[i]<<"\n";
        cerr<<"order "<<n<<" max "<<*max_element(out.begin(),out.end())<<endl;
    }
}
