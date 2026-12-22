// Monochromatic two-edge path extension. Standalone enumerator.
// Entries 0,1 are distinguished. Preserve one labelling in each orbit.
#include <iostream>
using namespace std;
constexpr int N=8;
int g[N],h[N],red[N];
int B(int i){return 1<<i;}
bool good(){
    for(int i=0;i<N;i++)red[i]=0;
    for(int i=0;i<N;i++)if(h[i]>=0){
        red[i]|=B(h[i]);
        red[h[i]]|=B(i);
    }
    for(int i=0;i<N;i++)for(int j=0;j<i;j++)if(g[i]&B(j)){
        if(red[i]&B(j)){if(red[i]&red[j])return false;}
        else{
            if((g[i]&~red[i])&(g[j]&~red[j]))return false;
            if(h[i]<0||h[j]<0)continue;
            int S=B(i)|B(j)|B(h[i])|B(h[j]);
            bool triangle=false;
            for(int a=0;a<N;a++)if(S&B(a))
                for(int b=0;b<a;b++)if((S&B(b))&&(g[a]&B(b))&&(S&g[a]&g[b]))triangle=true;
            if(!triangle)return false;
        }
    }
    return true;
}
bool find_heads(int i){
    if(i==N)return good();
    h[i]=-1;
    if(find_heads(i+1))return true;
    for(int j=0;j<N;j++)if(g[i]&B(j)){
        h[i]=j;
        if(find_heads(i+1))return true;
    }
    return false;
}
long long cnt=0,arcs=0,fail=0;
void gen(int i){
    if(i==N){
        ++cnt;
        h[0]=-1;
        if(!find_heads(1))++fail;
        if(g[0]&2){
            ++arcs;
            h[0]=1;
            if(!find_heads(1))++fail;
        }
        return;
    }
    for(int m=0;m<B(i);m++){
        bool ok=true;
        // Lexicographically greatest sequence of lower masks.
        for(int j=2;j<i;j++)if((m&(B(j)-1))>(g[j]&(B(j)-1)))ok=false;
        if(!ok)continue;
        for(int a=0;a<i;a++)if(m&B(a))
            for(int b=0;b<a;b++)if((m&B(b))&&(g[a]&B(b))&&(g[a]&g[b]&m))ok=false;
        if(!ok)continue;
        g[i]=m;
        for(int j=0;j<i;j++)if(m&B(j))g[j]|=B(i);
        gen(i+1);
        for(int j=0;j<i;j++)g[j]&=~B(i);
    }
}
int main(){
    gen(0);
    cout<<cnt<<" undefined, "<<arcs<<" arcs, "<<fail<<" failures\n";
    return fail!=0;
}
