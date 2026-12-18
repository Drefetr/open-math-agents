// Integer dual weights for row, charge, vertex and edge capacities.
// Neither the optimisation software nor its output estimates are needed.
#define COST36
#include "clauses12.cpp"
using I=long long;
int pc(int m){return __builtin_popcount(m);}
int main(int argc,char **argv){
 assert(argc==5);
 ifstream input(argv[1]),cert(argv[2]);assert(input&&cert);
 int target=atoi(argv[3]),cap=atoi(argv[4]);assert(cap>=0&&cap<=40);
 int e,g=0;
 while(input>>e){
    assert(e==target);n=0;clauses.clear();++g;
    int d=0;
    for(int i=0;i<12;i++){
        assert(input>>A[i]);assert(0<=A[i]&&A[i]<4096&&!(A[i]&bit(i)));
        d+=pc(A[i]);
        for(int j=0;j<i;j++)assert(((A[i]>>j)&1)==((A[j]>>i)&1));
    }
    assert(d==2*e);
    for(int i=0;i<12;i++)for(int j=0;j<i;j++)if(A[i]&bit(j))
      for(int k=0;k<j;k++)if(A[i]&A[j]&bit(k))T[n++]=bit(i)|bit(j)|bit(k);
    search(0,0);
    vector<vector<int>> ordered(clauses.begin(),clauses.end());
    auto price=[&](){I v;assert(cert>>v);assert(0<=v&&v<=1000000000);return v;};
    I fixed=price(),unit=price(),budget=10*fixed+cap*unit;
    vector<pair<int,I>> tax;
    auto add=[&](int m,int limit){
        I v=price();assert(limit>=0);
        if(v){budget+=limit*v;tax.emplace_back(m,v);}
    };
    for(int i=0;i<12;i++)add(bit(i),10-pc(A[i]));
    for(int i=0;i<12;i++)for(int j=i+1;j<12;j++)if(A[i]&bit(j))
      add(bit(i)|bit(j),5-pc(A[i]&A[j]));
    int length;assert(cert>>length);assert(length>=1&&length<=10000);
    vector<pair<int,I>> demands;I total=0,extra=0;
    for(int i=0;i<length;i++){
        int idx;assert(cert>>idx);assert(idx>=0&&idx<(int)ordered.size());
        I w=price();total+=w;demands.emplace_back(idx,w);
    }
    for(int m=1;m<4096;m++){
        if(pc(m)<3||pc(m)>7)continue;
        bool tf=true;
        for(int j=0;j<n;j++)if((m&T[j])==T[j])tf=false;
        if(!tf)continue;
        I value=0,allowance=fixed+(pc(m)-3)*unit;
        for(auto [idx,w]:demands)for(int x:ordered[idx])if((x&m)==x){value+=w;break;}
        for(auto [mask,w]:tax)if((mask&m)==mask)allowance+=w;
        extra=max(extra,value-allowance);
    }
    budget+=10*extra;
    assert(total>budget);
    cout<<g<<" "<<ordered.size()<<" "<<length<<" "<<total<<" "<<budget<<" "<<extra<<"\n";
 }
 string s;assert(input.eof()&&!(cert>>s)&&g>0);
}
