// Enumerate all graphs needed by the ten-link contact price test.
#define ONLY_LINK_FUNCTIONS
#include "MaxLink.cpp"

using Box = map<Key,vector<pair<G,Key>>>;

bool insert_new(Box& bucket, const G& g){
    Key K=key(g), S=K;
    sort(S.begin(),S.begin()+n);
    auto& B=bucket[S];
    for(const auto& b:B) if(same(g,b.first,K,b.second)) return false;
    B.emplace_back(g,K);
    return true;
}

// Cut failure persists under deletion.
bool two_inside(const G& g) {
    FOR(i,n)if(card(g[i])<2)return false;
    FOR(mask,bit(n-1)){
        int z=0;
        FOR(i,n){
            z+=card(g[i]&(bit(i)&mask ? mask : full^mask));
            if(z>=4)break;
        }
        if(z<4)return false;
    }
    return true;
}
void subgraphs(Box& box,const G& g) {
    if(!two_inside(g) || !insert_new(box,g))return;
    FOR(i,n)cout<<g[i]<<' ';
    cout<<'\n';
    FOR(i,n)FOR(j,i)if(g[i]&bit(j)) {
        G f=g;
        f[i]^=bit(j);
        f[j]^=bit(i);
        subgraphs(box,f);
    }
}
int main(){
    vector<G> prev(1);
    for(n=2;n<=10;++n){
        full=bit(n)-1;
        vector<G> current;
        Box parents,record;
        for(const G& g:prev)FOR(mask,bit(n-1))if(mask) {
            G f=g;
            f[n-1]=mask;
            for(bits t=mask;t;t&=t-1)f[pos(t)]=(f[pos(t)]&~mask)|bit(n-1);
            if(valid(f) && insert_new(parents,f))current.push_back(f);
        }
        if(n>=8)for(const G& g:current)subgraphs(record,g);
        prev.swap(current);
    }
}
