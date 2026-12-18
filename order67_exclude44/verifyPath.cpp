// Rebuild all orientation clauses. The certificate uses their lexicographic indices.
#define COST36
#include "clauses12.cpp"
#include <cstdint>
int main(int argc,char **argv){
 assert(argc==1);
 ifstream input("lightPath.txt"), cert("lightPathCert.txt");
 for(int g=0;g<42;g++){
    int e,cap,r;
    assert(input>>e>>cap);assert(35<=e&&e<=37&&cap==13);
    n=0;clauses.clear();
    for(int i=0;i<12;i++)assert(input>>A[i]);
    for(int i=0;i<12;i++)for(int j=0;j<i;j++)if(A[i]&bit(j))
      for(int k=0;k<j;k++)if(A[i]&A[j]&bit(k))T[n++]=bit(i)|bit(j)|bit(k);
    search(0,0);
    vector<vector<int>> ordered(clauses.begin(),clauses.end());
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
        if(cost<0||cost>4)continue;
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
    cout<<g+1<<" "<<ordered.size()<<" "<<r<<" "<<total<<" "<<peak<<"\n";
 }
 string s;assert(!(cert>>s)&&!(input>>s));
}
