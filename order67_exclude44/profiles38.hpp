// Included inside the degree assignment namespace.
int lim,largestT[12],minT;
void setLimit38(int s,int cost){
#ifdef LOCAL38
 lim=s+1;minT=0;
#else
 lim=s;minT=(40+s-cost)/2;
#endif
}
map<Sig,int> tops;
void read38(const char* path){
 ifstream f(path);int n,t;
 while(f>>n){
   Sig z{};assert(n<=8);
   for(int i=0;i<n;i++)assert(f>>z[i]);
   assert(f>>t);tops[z]=t;
 }
 assert(tops.size()>20);
#if defined(HEAVY35) || defined(HEAVY34) || defined(HEAVY33)
 ifstream g("domainContact35.csv");
#elif defined(LOCAL38)
 ifstream g("censusDomain.csv");
#elif defined(TRIPLE36)
 ifstream g("domainPaired36.csv");
#elif defined(FAMILY36)
 ifstream g("domain37.csv");
#elif defined(FAMILY37)
 ifstream g("domain38.csv");
#else
 ifstream g("syncDomain.csv");
#endif
 string l;getline(g,l);
 while(getline(g,l)){
   replace(l.begin(),l.end(),',',' ');stringstream r(l);int D,b,c,h,B,j,k,s,t,m;
   string choice="heavy10";
#ifndef LOCAL38
   assert(r>>choice);
#endif
   assert(r>>D>>b>>c>>h>>B>>j>>k>>s>>t>>m);
   if(D!=10)continue;
#ifdef HEAVY33
   if(choice=="heavy10"&&m==33)
#elif defined(HEAVY34)
   if(choice=="heavy10"&&m==34)
#elif defined(HEAVY35)
   if(choice=="heavy10"&&m==35)
#elif defined(FAMILY36)
#ifdef TRIPLE36
   if(choice=="heavy10"&&m==36&&t==TRIPLE36
#ifdef MAXS
      &&s<=MAXS
#endif
   )
#elif defined(MAX8)
   if(choice=="heavy10"&&m==36&&t==20)
#else
   if(choice=="heavy10"&&m==36)
#endif
#elif defined(FAMILY37)
   if(choice=="heavy10"&&m==37)
#else
   if(choice=="heavy10"&&m==38)
#endif
     domain[m].push_back({40+s-2*t,b-10+j+k,c-j,h-1-k,j,k});
 }
#ifdef HEAVY33
 assert(domain[33].size()==804);
 for(auto p:domain[33])assert(p[0]>=0&&p[0]<=16);
#elif defined(HEAVY34)
 assert(domain[34].size()==634);
 for(auto p:domain[34])assert(p[0]>=0&&p[0]<=14);
#elif defined(HEAVY35)
 assert(domain[35].size()==453);
 for(auto p:domain[35])assert(p[0]>=0&&p[0]<=12);
#elif defined(LOCAL38)
 assert(domain[38].size()==265);
#elif defined(FAMILY36)
#ifdef TRIPLE36
#ifdef MAXS
 assert(domain[36].size()>0);
#else
 assert(domain[36].size()==(TRIPLE36==18?18:TRIPLE36==19?65:124));
#endif
#elif defined(MAX8)
 assert(domain[36].size()==141);
#else
 assert(domain[36].size()==336);
#endif
#elif defined(FAMILY37)
 assert(domain[37].size()==184);
#else
 assert(domain[38].size()==73);
#endif
}
bool partial38(int i){
 for(int p=a[i]|bit(i);p;p&=p-1){
    int u=lo(p),s=wt(a[u]);
    if(w[u]==2){
       if(s>lim||(s==lim&&largestT[u]<minT))return false;
    }else if(s>12-(w[u]!=0))return false;
 }
 for(int p=a[i]&~(bit(i)-1);p;p&=p-1){
   int j=lo(p),d=pc(a[i]&a[j]);
   if(d>=5&&w[i]<2&&w[j]<2)return false;
   if(d>=4&&!w[i]&&!w[j])return false;
 }
 return true;
}
