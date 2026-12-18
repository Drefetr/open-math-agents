// Rebuild all orientation clauses. The certificate uses their lexicographic indices.
#define COST36
#include "clauses12.cpp"
#include <cstdint>
int main(){
 ifstream input("near35.txt"), cert("certNear35.txt");
 for(int g=0;g<16;g++){
    int e,r;
    assert(input>>e);assert(e==35);
    n=0;clauses.clear();
    for(int i=0;i<12;i++)assert(input>>A[i]);
    for(int i=0;i<12;i++)for(int j=0;j<i;j++)if(A[i]&bit(j))
      for(int k=0;k<j;k++)if(A[i]&A[j]&bit(k))T[n++]=bit(i)|bit(j)|bit(k);
    search(0,0);
    vector<vector<int>> ordered(clauses.begin(),clauses.end());
    // At entry 14 use separate certificates for charges <=17
    // and charge 18, when all row owners have degree eight.
    for(int narrow=0;narrow<=int(g==13);narrow++){
    int cap=g==13&&!narrow?17:18;
    assert(cert>>r);assert(r>0&&r<=1000);
    vector<pair<int,int>> used;
    int64_t total=0,peak=0;
    for(int i=0;i<r;i++){
        int idx,w;
        assert(cert>>idx>>w);assert(idx>=0&&idx<(int)ordered.size()&&w>0&&w<=10000000);
        total+=w;used.emplace_back(idx,w);
    }
    for(int m=0;m<4096;m++){
        int cost=__builtin_popcount(m)-3;
        if(cost<0||cost>(narrow?2:4))continue;
        bool tf=true;
        for(int j=0;j<n;j++)if((m&T[j])==T[j])tf=false;
        if(!tf)continue;
        int64_t value=0;
        for(auto [idx,w]:used)
           for(int x:ordered[idx])if((x&m)==x){value+=w;break;}
        if(!cost)assert(!value);
        else peak=max(peak,(value+cost-1)/cost);
    }
    assert(total>cap*peak);
    cout<<g+1<<" "<<ordered.size()<<" "<<r<<" "<<total<<" "<<peak<<" "<<cap<<"\n";
    }
 }
 string s;assert(!(cert>>s)&&!(input>>s));
}
