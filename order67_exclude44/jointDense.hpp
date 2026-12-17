// Additional test for selected rows at the fixed weight assignment.
int eligible[4096];
vector<int> candidates[12],chosen;
long long steps;
bool assignRows(int one,int two,int left){
 if(++steps>100000)return true;
 if(!one)return true;
 if(pc(one)+pc(two)>4*left)return false;
 int i=lo(two?two:one);
 for(int m:candidates[i]){
   int cost=pc(m)-3;
   if(cost>left||((m&two)&~eligible[m]))continue;
   int hits=eligible[m]&one;
#ifdef ROOT_STAGE
   for(int p=hits;p;p&=p-1)if(!rooted(m,lo(p),count9,count10))hits^=p&-p;
   if(!(hits&bit(i)))continue;
#endif
   bool ok=true;
   for(int p=m;p;p&=p-1){
      int u=lo(p);
      int c=8+w[u]-pc(a[u]);
      if(c!=2)continue;
#ifdef ROOT_STAGE
      if(!rooted(m,u,count9,count10)){ok=false;break;}
#endif
      if(!(eligible[m]&bit(u))||!(a[u]&m)){ok=false;break;}
      int count=0;
      for(int r:chosen)if(r&bit(u)){
        if(++count>1||!indep(a,m&r)){ok=false;break;}
        for(int h=a[u];h;h&=h-1)if(pc(a[u]&a[lo(h)])==1&&!((m|r)&(h&-h)))ok=false;
      }
      if(!ok)break;
   }
   if(!ok)continue;
   chosen.push_back(m);
   bool done=assignRows((one&~hits)|two,two&~hits,left-cost);
   chosen.pop_back();
   if(done)return true;
 }
 return false;
}
bool jointRows(int one,int two,int cap){
 steps=0;
 return assignRows(one,two,cap);
}
