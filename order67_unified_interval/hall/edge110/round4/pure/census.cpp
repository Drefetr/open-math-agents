// Labelled two-bare bases on eleven positions, up to explicit isomorphism.
#include "Census.hpp"

namespace {
unordered_map<uint64_t,vector<int>> tag;
vector<Graph> store_base;
void insert_unique(const Graph& f,M b1,M b2){
   Graph g=f;
   g[11]=b1; g[12]=b2;
   EACH(j,b1) g[j]|=B(11);
   EACH(j,b2) g[j]|=B(12);
   // Encode the two distinguished edges by two auxiliary vertices.
   // Each must map to an auxiliary vertex. Preserve the original graph.
   assert(n==8);
   n=12;
   Labels lab{};
   auto& vec=tag[partition(g,lab)];
   for(int id:vec){
      const Graph& h=store_base[id];
      Labels ll{}; partition(h,ll);
      Graph av{};
      for(int i=0;i<=12;i++)for(int j=0;j<=12;j++)if ((i<11)==(j<11)&&lab[i]==ll[j]) av[i]|=B(j);
      if(iso(g,h,av,B(13)-1)) {n=8;return;}
   }
   vec.push_back(store_base.size());
   store_base.push_back(g);
   n=8;
}

} // namespace
int main(){
    int visits=0;
    generate(9,9,[&](const Graph& g,int order,M bare,M extra) {
        assert(order==11 && bare && extra);
        ++visits;
        insert_unique(g,bare,extra);
    });
    assert(visits==3369833 && store_base.size()==357102);
    cout<<"unique "<<store_base.size()<<endl;
    for(auto g:store_base){
        EACH(i,B(11)-1)cout<<(g[i]&(B(11)-1))<<" ";
        cout<<g[11]<<" "<<g[12]<<"\n";
    }
}
