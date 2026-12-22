using Perm=array<int,256>;
vector<Perm> maps;
vector<int> stabilizer[13];
int level[13];
void setupOrbits(){
 maps.clear();array<int,8> p{};iota(p.begin(),p.end(),0);
 do{
   bool ok=true;
   for(int i=0;i<d&&ok;i++){
     if(pc(a[i])!=pc(a[p[i]]))ok=false;
     for(int j=0;j<i;j++)if(((a[i]>>j)^(a[p[i]]>>p[j]))&1)ok=false;
   }
   if(!ok)continue;
   Perm z{};
   for(int m=1;m<bit(d);m++)z[m]=z[m&(m-1)]|bit(p[lo(m)]);
   maps.push_back(z);
 }while(next_permutation(p.begin(),p.begin()+d));
 stabilizer[d].resize(maps.size());
 iota(stabilizer[d].begin(),stabilizer[d].end(),0);
 level[d]=d;
}
// The previous extension masks are fixed pointwise by this group.
// A larger image of this mask would increase the sorted tuple.
// Keep its stabilizer for the next extension.
bool extend(int i,int m){
 auto &old=stabilizer[level[i]],&fresh=stabilizer[i+1];
 level[i+1]=level[i];
 if(old.size()==1)return true;
 fresh.clear();
 for(int p:old){
   int b=maps[p][m];if(b>m)return false;if(b==m)fresh.push_back(p);
 }
 if(fresh.size()==old.size())return true;
 level[i+1]=i+1;
 return true;
}
