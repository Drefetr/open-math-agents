// Independent regeneration of the short final certificate. No graph files.
#include <algorithm>
#include <cassert>
#include <iostream>

#ifdef NDEBUG
#error Assertions are part of this verification.
#endif
using namespace std;

struct Links {
    int n, all, deg[9]{}, adj[9]{};
    long long graphs=0, markings=0;
    explicit Links(int order): n(order), all((1<<n)-1) {}
    static int size(int s){return __builtin_popcount((unsigned)s);}
    static int bit(int i){return 1<<i;}
    int edges(int mask) const {
        int count=0;
        for(int i=0;i<n;i++) if(mask&bit(i))
            count+=size(adj[i]&mask&(bit(i)-1));
        return count;
    }
    void verify() {
        for(int i=0;i<n;i++){
            assert(size(adj[i])==deg[i] && !(adj[i]&bit(i)));
            assert(!edges(adj[i]));
        }
        // Every bipartition leaves at least two internal edges.
        for(int s=0;s<bit(n-1);s++) if(edges(s)+edges(all^s)<2) return;
        graphs++;
        int t=edges(all);
        int positive=0, class2=0, weight[9]{};
        assert(n!=9 || (t<=16 && (t<16 || deg[0]>=3)));
        for(int i=0;i<n;i++){
            int near=bit(i)|adj[i];
            for(int j=0;j<n;j++) if(adj[i]&bit(j)) near|=adj[j];
            int far=all^near;
            assert(size(far)>=edges(far));
            if(size(far)>edges(far)) positive|=bit(i);
            if(deg[i]==2) class2|=bit(i);
            weight[i]=size(far)-edges(far);
        }
        // One bit for each neighbour of degree eight.
        for(int light=0;light<=all;light++){
            int D=20-2*t+n-size(light);
            if(n==9 && D<0) continue;
            bool ok=true;
            if(n==8) for(int i=0;i<n;i++) if(light&bit(i))
                if(deg[i]==4 || size(adj[i]&light)>1) ok=false;
            if(!ok) continue;
            int mixed=n==8 ? all^light : light;
            int cost=0;
            // Each row is indexed by the number of common eights, in reverse
            // order to the table indexed by the number of common nines.
            const int price[3][5]={{0,0,0},{2,2,3,4},{2,4,4,4,4}};
            for(int i=0;i<n;i++) if(mixed&bit(i))
                cost+=price[deg[i]-2][size(adj[i]&light)];
            int W=0;
            for(int i=0;i<n;i++) if(!(light&bit(i))) W+=weight[i];
            int excess=2*t-12-cost-2*W;
            if(n==9){
                int two=class2&~light;
                excess=2*t-30+cost-2*W+2*D;
                excess+=min(D,size(two))-size(two&positive);
            }
            assert(excess<=0);
            markings++;
        }
    }
    // Assign the upper triangle one row at a time. On entry adj[j] for
    // j>=i records exactly its neighbours in preceding rows.
    void row(int i){
        if(i==n){ verify(); return; }
        int k=deg[i]-size(adj[i]);
        if(k<0 || k>n-i-1) return;
        int future=all^(bit(i+1)-1);
        for(int s=future;;s=(s-1)&future){
            if(size(s)==k){
                bool ok=true;
                for(int j=i+1;j<n;j++){
                    int d=size(adj[j])+!!(s&bit(j));
                    if(d>deg[j] || d+n-i-2<deg[j]) ok=false;
                    if(!(s&bit(j))) continue;
                    if(adj[j]&adj[i]) ok=false; // triangle with an earlier vertex
                    if(j>i+1 && deg[j]==deg[j-1] && adj[j]==adj[j-1] && !(s&bit(j-1)))
                        ok=false;
                }
                if(ok){
                    adj[i]|=s;
                    for(int j=i+1;j<n;j++) if(s&bit(j)) adj[j]|=bit(i);
                    row(i+1);
                    for(int j=i+1;j<n;j++) if(s&bit(j)) adj[j]^=bit(i);
                    adj[i]^=s;
                }
            }
            if(!s) break;
        }
    }
    void degrees(int i,int lo,int sum){
        if(i==n){ if(sum%2==0) row(0); return; }
        for(int d=lo;d<=4;d++){
            deg[i]=d;
            degrees(i+1,d,sum+d);
        }
    }
    void run(){
        degrees(0,2,0);
        assert(graphs==(n==8?27:511) && markings==(n==8?1865:164856));
        cout<<n<<" vertices, "<<graphs<<" labellings, "<<markings<<" degree markings\n";
    }
};
int main(){
    Links(8).run();
    Links(9).run();
    for(int b=0;b<=18;b+=2){
        int a=23-b, m=(8*a+9*b)/2;
        int upper=12*a+30*b;
        assert(upper<6*m);
    }
    cout<<"All integer comparisons passed\n";
}
