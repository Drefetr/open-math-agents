// A contact in a two- or three-element set is labelled by
// (degree within the set, intersection with the internal neighbourhood).
ifstream dat;
using Sig3=array<int,3>;
unordered_set<ll> triples[12][3];
bool exactStage;
#ifdef SUPPORT36
vector<Sig3> whole[12][3];
#endif
ll encode3(Sig3 u){
 sort(u.begin(),u.end());return (ll(u[0])<<28)|(ll(u[1])<<14)|u[2];
}
void loadTriples(){
 for(int i=0;i<12;i++){
   int b;assert(dat>>b&&b==a[i]);
   for(auto&v:triples[i])v.clear();
#ifdef SUPPORT36
   for(auto&v:whole[i])v.clear();
#endif
 }
 int i,k;
 while(true){
   assert(dat>>i);if(i<0)break;
   assert(dat>>k);int c=8+k-pc(a[i]);assert(c==2||c==3);
   Sig3 z{};for(int j=0;j<c;j++)assert(dat>>z[j]);
#ifdef SUPPORT36
   whole[i][k].push_back(z);
#endif
   for(int p=1;p<bit(c);p++){
     Sig3 u{};
     // 0 = isolate, 1 = star leaf, 2 = single-edge endpoint,
     // 3 = centre of a two-edge star. The contacts are degree-sorted.
     for(int j=0;j<c;j++)if(p&bit(j)){
       int degree=z[j]>>12;
       u[j]=z[j]+(degree==(z[c-1]>>12)?4096:0);
       assert(u[j]<16384);
     }
     triples[i][k].insert(encode3(u));
   }
 }
}
bool tupleOK(int i,int m){
 Sig3 r{m};int n=1;
 for(int x:selected)if(x&bit(i))r[n++]=x;
 Sig3 options{};
 for(int j=0;j<n;j++){
   int z=detail[r[j]][i],t=typ[r[j]];
   if(outside[i]==3){
      if(z&t)options[j]|=1;
      if((z>>3)&t)options[j]|=2;
   }
   if(hits[r[j]]&bit(i)){
      if((z>>3)&t)options[j]|=4;
      if(outside[i]==3&&((z>>6)&t))options[j]|=8;
   }
   if(!options[j])return false;
 }
 for(int j=n;j<3;j++)options[j]=1;
 for(int b=options[0];b;b&=b-1)
 for(int c=options[1];c;c&=c-1)
 for(int d=options[2];d;d&=d-1){
    Sig3 z{lo(b),lo(c),lo(d)};bool ok=true;
    for(int j=0;j<n;j++)for(int h=0;h<j;h++)
      if((z[j]+z[h]==4)&&!indep(a,r[j]&r[h]))ok=false;
    if(!ok)continue;
    for(int j=0;j<n;j++)z[j]=4096*z[j]+(r[j]&a[i]);
    if(triples[i][w[i]].count(encode3(z)))return true;
 }
 return false;
}
