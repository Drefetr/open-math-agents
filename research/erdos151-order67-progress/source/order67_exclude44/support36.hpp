// At positions with two or three contacts retain only supported whole tuples.
vector<int> catalog;
int localType[4096],centerMask[4096];
void buildSupport(){
 assert(exactStage);
 for(int i=0;i<12;i++)assert(pc(a[i])>=3&&pc(a[i])<=8);
 catalog.clear();
 for(int m=1;m<=full;m++){
    if(pc(m)<3||pc(m)>7||!tf(a,m))continue;
    int mask=7;
    for(int p=m;p&&mask;p&=p-1)mask&=lookup(1,key(a,m,lo(p)));
    if(!mask)continue;
    owner[m]=mask;catalog.push_back(m);
    for(int p=m;p;p&=p-1)detail[m][lo(p)]=extra[key(a,m,lo(p))];
 }
}
int available[12][24576],allowedRole[12][24576],serial36;
bool allSupport(){
 vector<int> live;
 for(int m:catalog){
    if(!usable(m))continue;
    int z=types(m);
    if(sum(m)>profileS-2)z&=3;
    for(int p=m;p&&z;p&=p-1){
       int i=lo(p);
       if(w[i]==2)z&=bit(1+min(2,profileS-sum(a[i])))-1;
       for(int q=graphHeavy&m&~(bit(i)|a[i]);q;q&=q-1)
          if(pc(a[i]&a[lo(q)])+1>5+w[i])z=0;
    }
    if(!z)continue;
    localType[m]=z;live.push_back(m);
    centerMask[m]=0;
    for(int p=m;p;p&=p-1){
       int i=lo(p);
       if(outside[i]<=3&&(!req[i]||!peel(a,m^bit(i)))&&(root(i,m)&bit(w[i]))&&testDirect(i,m))centerMask[m]|=bit(i);
    }
 }
 for(;;){
   ++serial36;
   for(int m:live)for(int p=m;p;p&=p-1){
     int i=lo(p);if(outside[i]>3)continue;
     for(int k=0;k<outside[i];k++)if(localType[m]&(detail[m][i]>>(3*k))){
       int r=k*4096+(m&a[i]);
       available[i][r]=serial36;
       if(centerMask[m]&bit(i))available[i][r+4096*3]=serial36;
     }
   }
   for(int i=0;i<12;i++)if(outside[i]<=3){
     bool ok=false;
     for(auto z:whole[i][w[i]]){
        int c=outside[i],deg=z[c-1]>>12;
        bool yes=true;
        for(int j=0;j<c;j++)if(available[i][z[j]+((z[j]>>12)==deg?4096*3:0)]!=serial36)yes=false;
        if(!yes)continue;
        ok=true;
        for(int j=0;j<c;j++)allowedRole[i][z[j]+((z[j]>>12)==deg?4096*3:0)]=serial36;
     }
     if(!ok)return false;
   }
   bool changed=false;int n=0;
   for(int m:live){
     int z=localType[m];
     for(int p=m;p&&z;p&=p-1){
       int i=lo(p);if(outside[i]>3)continue;
       int u=0;
       for(int k=0;k<outside[i];k++){
         int r=k*4096+(m&a[i]);
         if(allowedRole[i][r]==serial36||((centerMask[m]&bit(i))&&allowedRole[i][r+4096*3]==serial36))
           u|=detail[m][i]>>(3*k);
       }
       z&=u;
     }
     if(z!=localType[m])changed=true;
     localType[m]=z;if(z)live[n++]=m;
   }
   live.resize(n);
   if(!changed)return true;
 }
}
