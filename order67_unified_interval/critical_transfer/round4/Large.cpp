#include <array>
#include <cassert>
#include <fstream>
#include <sstream>
#include <iostream>
#include <map>
#include <vector>
#include <algorithm>
using namespace std;
int bits(int m){return __builtin_popcount(m);}
int main(int argc,char**argv){
    assert(argc==2);
    ifstream in(argv[1]);
    string s;
    map<vector<int>,int> rows;
    array<int,13> g{};
    map<int,int> nc;
    assert(in);
    while(getline(in,s)){
        istringstream stream(s);
        int n=0;
        while(stream>>g[n]){n++;assert(n<=12);}
        nc[n]++;
        if(n<10)continue;
        assert(n<=12);
        // Every possible heavy set contains the positions of codegree >4.
        int univ=(1<<n)-1, forced=0;
        int cap=(n==12?4:n==11?10:12);
        for(int i=0;i<n;i++)if(bits(g[i])>4)forced|=1<<i;
        if(bits(forced)>cap)continue;
        for(int extra=univ^forced;;extra=(extra-1)&~forced&univ){
            int h=forced|extra,q=bits(h);
            if(q<=cap){
                vector<int> lab(n);
                // Opposite 8 and 9 offers in Links.cpp give the exclusions below.
                int large=0;
                bool ok=true;
                for(int i=0;i<n;i++){
                    int p=bits(g[i]),j=bits(g[i]&h);
                    lab[i]=10*p+j;
                    if(!(h>>i&1)){
                        if((p==4&&j<3)||(p==2&&j==0)){ok=false;break;}
                    }else if(p>5 || (p==5&&j<4))large|=1<<i;
                }
                if(ok&&q+bits(large)<=cap){
                    vector<int> v{n,q,bits(large)};
                    int t=0;
                    for(int i=0;i<n;i++){
                        if(!(h>>i&1))v.push_back(10*lab[i]);
                        t+=bits(g[i]);
                    }
                    sort(v.begin()+3,v.end());
                    rows[v]=max(rows[v],t/2);
                }
            }
            if(!extra)break;
        }
    }
    assert(in.eof());
    assert((nc==map<int,int>{{8,7},{9,61},{10,882},{11,14002},{12,278316}}));
    nc.clear();
    for(auto &[r,t]:rows){cout<<t<<" ";nc[r[0]]++;for(int j:r)cout<<j<<' ';cout<<'\n';}
    for(auto [d,k]:nc)cerr<<d<<" rows "<<k<<"\n";
}
