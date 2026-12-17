#include "peel.hpp"
void change(G& a,int i,int m){
 a[i]=m;
 for(int j=0;j<13;j++)a[j]=(a[j]&~bit(i))|((m>>j&1)<<i);
}
long long checks;
bool direct(G a){
 Screen s{};s.budget=5000;
 checks++;
 return s.run(a.data());
}
bool test9(const G &a,int i,const vector<int>& rows){
 int d=pc(a[i]);
 if(d<6)return true;
 // Called only if H minus i is colourable by orientation.
 if(d>7)return false;
 for(int p=a[i];p;p&=p-1)if(d==7&&!(a[lo(p)]&a[i]))return false;
 vector<int> choices;
 for(int m:rows){
   if(!(m&bit(i)))continue;
   int q=m^bit(i),n=pc(a[i]&q);
   if(n>3||(d==7&&n==0))continue;
   bool bad=false;
   for(int p=a[i]&q;p;p&=p-1)if(pc(a[lo(p)]&a[i])>=4)bad=true;
   if(bad)continue;
   G b=a;change(b,i,q);
   if(direct(b))continue;
   if(d==6)return true;
   choices.push_back(q);
 }
 return d==7&&joint(a,i,choices,true);
}
unordered_set<ll> catalog;
bool signature(const G& a,int h){
 if(pc(h)>9)return false;
 int r[9],n=0;
 for(int p=h;p;p&=p-1){
   int j=lo(p),b[4],f=0;
   if(pc(a[j]&h)>4)return false;
   for(int q=a[j]&h;q;q&=q-1)b[f++]=pc(a[lo(q)]&h);
   sort(b,b+f);int t=1;
   for(int i=0;i<f;i++)t=5*t+b[i];
   r[n++]=t;
 }
 sort(r,r+n);ll code=1;
 for(int i=0;i<n;i++)code=code*1024+r[i];
 return catalog.count(code);
}
void crosscheck(const char* file){
 ifstream f(file);
 int n,count=0;
 while(f>>n){
   G a{};
   assert(n==8||n==9);
   for(int i=0;i<n;i++)assert(f>>a[i]);
   for(int m=0;m<bit(n);m++)assert(signature(a,m));
   count++;
 }
 assert(count>7);
}
int main(int argc,char**argv){
 assert(argc==3);ifstream tab(argv[1]);ll z;while(tab>>z)catalog.insert(z);
 assert(catalog.size()>100);crosscheck(argv[2]);
 ll t;long long total=0,ok=0;
 while(cin>>t){
   int w;for(int i=0;i<11;i++)assert(cin>>w);
   G A=graph(t);vector<int> V;
   for(int i=0;i<11;i++){
     G b=A;change(b,i,0);
     if(direct(b))V.push_back(i);
   }
   assert(V.size()==11);
   sort(V.begin(),V.end(),[&](int i,int j){return pc(A[i])>pc(A[j]);});
   cerr<<t<<" "<<V.size()<<" ";
   long long left=0;
   vector<int> ext;
   for(int m=0;m<2048;m++)if(peel(A,m))ext.push_back(m);
   for(int y:ext)for(int x:ext)for(int edge=0;edge<=1;edge++){
      if(!edge&&x>y)continue;
      G a=A;change(a,11,y);change(a,12,x|edge*L);
      total++;
      if(!peel(a,a[12]))continue;
      bool good=true;
      for(int i:V)if(pc(a[i])>7||!signature(a,a[i]))good=false;
      if(!good||!signature(a,a[11])||!signature(a,a[12]))continue;
      vector<int> rows;
      for(int m=0;m<8192;m++)if(pc(m)>=3&&pc(m)<=6&&tf(a,m))rows.push_back(m);
      for(int i:V)if(!test9(a,i,rows)){good=false;break;}
      if(good){left++;cout<<t<<" "<<y<<" "<<(x|edge*L)<<"\n";}
   }
   cerr<<left<<endl;ok+=left;
 }
 cerr<<"total "<<total<<" checks "<<checks<<" left "<<ok<<endl;
}
