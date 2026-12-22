// Independent audit of the order-28, 126-edge prices on the small stars.
// Enumerate weights in descending position order. Track retained sets rather
// than losses. Nonnegative provisional costs trigger simultaneous propagation.
#include <algorithm>
#include <array>
#include <cassert>
#include <climits>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
using namespace std;

using Cost = long long;
inline int size_of(int s) { return __builtin_popcount((unsigned)s); }
inline int first(int s) { return __builtin_ctz((unsigned)s); }
inline int bit(int i) { return 1<<i; }
constexpr int cap[] = {17,17,17,16,8};
Cost A,B,C, match89[1<<19], pay89[1<<19], pay99[1<<19];
Cost plain[2][5], demand[2][5], factor[5][4];

void prices(const char* name) {
    ifstream input(name);
    int l,m,h,r;
    Cost p;
    while(input>>l>>m>>h>>r>>p) {
        if(l==-1) A=p;
        else if(l==-2) B=p;
        else if(l==-3) C=p;
        else if(l==-4) factor[m][h]=p;
        else if(l==6) pay89[m]=p;
        else if(l==8) pay99[m]=p;
        else if(m==1) match89[h]=p;
        else if(h) demand[l][m]=p;
        else plain[l][m]=p;
    }
    assert(input.eof() && 28*A-28*B+6*C==32934);
}

struct Search {
    int d, H, heavy, large;
    int g[9], degree[9], w[9], inside[512], weak;
    long long tried=0, screened=0, passed=0;
    Cost upper=LLONG_MIN;
    int root[9]; // largest retained set in a start, with the centre gone
    int forced[9]; // starts known to retain the specified position

    void seed(istringstream& row) {
        H=bit(d)-1;
        for(int i=0;i<d;i++) {
            row>>g[i];
            degree[i]=size_of(g[i]);
        }
        int ignored;
        row>>heavy>>ignored>>large;
        assert(row && !(large & ~heavy));
        weak=0;
        for(int m=0;m<=H;m++) {
            int sum=0;
            for(int i=0;i<d;i++) if(m&bit(i)) sum+=size_of(g[i]&m);
            assert(sum%2==0);
            inside[m]=sum/2;
        }
        for(int i=0;i<d;i++) {
            int rest=H-bit(i);
            for(int a=0;a<=H;a++) if(!(a&bit(i)) && inside[a]+inside[rest-a]<2) {
                weak |= bit(i);
                break;
            }
        }
    }

    // Reverse supply only constrains common positions. A forward start
    // may test all eight remaining positions, since none is protected.
    bool available(int v,bool reverse) const {
        if(d!=9 || (weak&bit(v))) return false;
        int others=H-bit(v);
        int tested=reverse ? g[v] : others;
        int tight=0;
        for(int a=tested;a;a&=a-1) {
            int i=first(a);
            int left=w[i]-bool(g[v]&bit(i));
            if(left<0) return false;
            if(left==0) tight|=bit(i);
        }
        for(int a=tight;a;a&=a-1) {
            int i=first(a);
            if(size_of(g[i]&others)>3 || size_of(g[i]&tight)>1) return false;
        }
        return true;
    }

    // Peel until every remaining position can lose the centre and all
    // missing positions. This computes a greatest fixed point.
    int peel(int u) const {
        while(true) {
            int bad=0;
            for(int a=u;a;a&=a-1) {
                int i=first(a);
                if(w[i]+size_of(g[i]&u)<=degree[i]) bad|=bit(i);
            }
            if(!bad) return u;
            u-=bad;
        }
    }

    int remaining(int u) const {
        int z=H-u, result=126-d+inside[z]-7*size_of(z);
        for(;z;z&=z-1) result-=w[first(z)];
        return result;
    }

    bool possible(int v,int u) const {
        int e=remaining(u);
        int prescribed=7+w[v]-degree[v]+size_of(g[v]&u);
        if(e<67 || 27-d+size_of(u)-prescribed<11) return false;
        if(d-size_of(u)<4) return true;
        int fee=2+size_of(g[v]&u);
        for(int a=forced[v];a;a&=a-1) {
            int here=g[v]&root[first(a)];
            int removed=size_of(here&~u);
            if(!here) fee=10+size_of(g[v]&u);
            else if(removed==0) fee=max(fee,10);
            else if(removed==1) fee=max(fee,6);
        }
        return e>=63+fee;
    }

    bool joint(int u,int starts) const {
        if(d-size_of(u)<4) return true;
        int e=remaining(u), spare=e-67;
        if(spare<0) return false;
        if(spare>2) return true;
        int common=0;
        for(int a=starts&~u;a;a&=a-1) {
            int i=first(a);
            if(!(root[i]&~u)) common|=bit(i);
        }
        assert(common);
        int r=4+(inside[common]!=0);
        int need=size_of(common)+r;
        // Instead of bounding the number of deficient vertices, compute
        // how many must occur and check that many directly.
        int deficit=8*(27-d+size_of(u))-2*e-6*spare;
        int required=max(0,(deficit+7-r)/(8-r));
        if(required && need>12) return false;
        for(int a=common;a;a&=a-1) {
            int i=first(a);
            if(required>7+w[i]-degree[i]) return false;
            int used=d-8 + required*max(need-8,0);
            for(int b=g[i];b;b&=b-1) used+=w[first(b)];
            if(used>cap[w[i]]) return false;
        }
        return true;
    }

    void audit() {
        tried++;
        Cost total=A-B*(d-8)+C*(2*inside[H]-3*d);
        Cost due[9]={}, strict[9]={};
        for(int i=0;i<d;i++) {
            int h=0;
            for(int a=g[i];a;a&=a-1) h+=bit(4*w[first(a)]);
            assert(h<(1<<19));
            int m=w[i];
            if(m>=2) {
                total-=plain[d-8][m];
                due[i]=demand[d-8][m];
                if(d==8) {
                    total-=factor[m][0]*degree[i]+factor[m][1]*size_of(g[i]&~heavy);
                    if(degree[i]==2) due[i]+=factor[m][2];
                    strict[i]=factor[m][3];
                }
            } else if(d==8 && m==1) {
                total+=match89[h];
                due[i]=pay89[h];
            } else if(d==9) {
                if(!m) total-=match89[h];
                if(m) due[i]=pay99[h];
                if(available(i,true)) total+=m ? pay99[h] : pay89[h];
            }
        }
        if(total<0) {
            upper=max(upper,total);
            return;
        }
        screened++;
        int starts=0;
        for(int i=0;i<d;i++) {
            forced[i]=0;
            if(!available(i,false)) {
                starts|=bit(i);
                root[i]=peel(heavy&~bit(i));
            }
        }
        for(int a=starts;a;a&=a-1)
            if(!joint(root[first(a)],starts)) return;
        bool added;
        do {
            added=false;
            for(int a=starts;a;a&=a-1) {
                int v=first(a), u=root[v];
                if(!possible(v,u)) return;
                for(int b=u;b;b&=b-1) {
                    int j=first(b);
                    if((forced[j]&bit(v)) || possible(v,peel(u-bit(j)))) continue;
                    forced[j]|=bit(v);
                    added=true;
                }
            }
        } while(added);
        for(int i=0;i<d;i++) if(forced[i]) {
            total-=due[i];
            for(int a=forced[i];a;a&=a-1) if(!(root[first(a)]&g[i])) {
                total-=strict[i];
                break;
            }
        }
        passed++;
        upper=max(total,upper);
        assert(total<0);
    }

    void enumerate(int i,int budget) {
        if(i<0) {
            audit();
            return;
        }
        int hi=heavy&bit(i) ? min(4,budget) : 0;
        int lo=large&bit(i) ? 2 : int(bool(heavy&bit(i)));
        for(w[i]=hi;w[i]>=lo;--w[i]) enumerate(i-1,budget-w[i]);
    }
};

int main(int argc,char** argv) {
    assert(argc==3);
    prices(argv[2]);
    ifstream seeds(argv[1]);
    Search s[2];
    string line;
    while(getline(seeds,line)) {
        istringstream row(line);
        int d;
        row>>d;
        assert(d==8||d==9);
        auto& check=s[d-8];
        check.d=d;
        check.seed(row);
        check.enumerate(d-1,17);
    }
    for(auto& z:s) {
        cout<<z.d<<" "<<z.tried<<" "<<z.screened<<" "<<z.passed<<" "<<z.upper<<endl;
        assert(z.tried && z.upper<0);
    }
}
