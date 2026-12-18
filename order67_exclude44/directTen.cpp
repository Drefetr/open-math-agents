// Check all possible rows of a centre at the final degree-seven position.
#include "peel.hpp"
#include "fastHeads.hpp"

int main(){
    int e, graphs=0;
    while(cin>>e){
        G a{};
        for(int i=0;i<12;i++)assert(cin>>a[i]);
        const int x=11;
        assert(e==33 && pc(a[x])==7);
        int trials=0;
        for(int m=0;m<4096;m++){
            if(!(m&bit(x)) || pc(m)<3 || pc(m)>7 || !tf(a,m))continue;
            // Put the owner of the row m at x, retaining the other eleven positions.
            G g=a;
            g[x]=m^bit(x);
            for(int j=0;j<x;j++)
                g[j]=(a[j]&~bit(x))|(((g[x]>>j)&1)<<x);
            FastHeads s{};
            s.budget=100000;
            assert(s.run(g.data()));
            ++trials;
        }
        assert(trials==402);
        cout<<++graphs<<" "<<trials<<"\n";
    }
    assert(cin.eof() && graphs==3);
}
