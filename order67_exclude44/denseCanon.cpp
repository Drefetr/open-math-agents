#include "peel.hpp"
G a;
G canonical(vector<int> cells){
 for(;;){
   vector<int> next;
   for(int p:cells){
     map<vector<int>,int> parts;
     for(int q=p;q;q&=q-1){
       int i=lo(q);vector<int> z;
       for(int r:cells)z.push_back(pc(r&a[i]));
       parts[z]|=bit(i);
     }
     for(auto &v:parts)next.push_back(v.second);
   }
   if(next.size()==cells.size())break;
   cells=next;
 }
 for(int i=0;i<int(cells.size());i++)if(pc(cells[i])>1){
    G best{};set<int> seen;
    for(int q=cells[i];q;q&=q-1){
       int x=lo(q);if(!seen.insert(a[x]).second)continue;
       auto more=cells;more[i]^=bit(x);more.insert(more.begin()+i,bit(x));
       best=max(best,canonical(more));
    }
    return best;
 }
 G b{};
 for(int i=0;i<12;i++)for(int j=0;j<12;j++)if(a[lo(cells[i])]&cells[j])b[i]|=bit(j);
 return b;
}
int main(){
 int e;set<G> seen;
 while(cin>>e){
   for(int i=0;i<12;i++)assert(cin>>a[i]);
   G b=canonical({4095});if(!seen.insert(b).second)continue;
   cout<<e;for(int i=0;i<12;i++)cout<<" "<<b[i];cout<<"\n";
 }
}
