// Included by pack36.cpp instead of its search routine. Does not change
// the certificate format, charging rule, or verification.
namespace arcPacking {
using U=unsigned long long;
using B=__uint128_t;
B b(int k){return B(1)<<k;}
U u(int k){return U(1)<<k;}
int first(B x){return U(x)?__builtin_ctzll(U(x)):64+__builtin_ctzll(U(x>>64));}
int size128(B x){return __builtin_popcountll(U(x))+__builtin_popcountll(U(x>>64));}
B opts[64],bad[128],outgoing[12];
int src[128],dst[128],edge[128],arcs;
U hit[128];
// Index the arcs in triangles. Each arc hits all triangles containing
// that edge. bad[t] lists the opposite arcs which would cause a conflict
// with t. The outgoing masks separately enforce one choice per tail.
void setup(){
 B target[12]={};
 int arc[12][12];arcs=0;
 for(int i=0;i<12;i++){
   outgoing[i]=0;H[i]=-1;
   for(int p=A[i];p;p&=p-1){
      int j=lo(p);if(!(A[i]&A[j]))continue;
      assert(arcs<127);
      src[arcs]=i;dst[arcs]=j;edge[arcs]=bit(i)|bit(j);arc[i][j]=arcs;
      outgoing[i]|=b(arcs);target[j]|=b(arcs);hit[arcs++]=0;
   }
 }
 for(int i=0;i<12;i++){
   B allow=target[i];
   for(int p=A[i];p;p&=p-1)allow|=target[lo(p)];
   for(B p=outgoing[i];p;p&=p-1){
     int t=first(p),j=dst[t];B z=0;
     for(int q=A[i]&~(A[j]|bit(j));q;q&=q-1)z|=outgoing[lo(q)];
     bad[t]=z&~allow;
   }
 }
 assert(n<64);
 for(int s=0;s<n;s++){
    B z=0;
    for(int p=T[s];p;p&=p-1)for(int q=T[s]^(p&-p);q;q&=q-1)z|=b(arc[lo(p)][lo(q)]);
    for(B p=z;p;p&=p-1)hit[first(p)]|=u(s);
    opts[s]=z;
 }
}
// live contains arcs available after previous choices. freeArc contains
// arcs with no conflict against active. The remaining conflict allowance
// is cost. Retain every graph which runs out of search steps.
void choose(U rem,B live,B freeArc,B active,int used,int cost){
   if(--steps<0)return;
   if(!rem){append(used);return;}
   // Prefer triangles with few conflict-free options.
   B opt=0;
   int best=1000;
   for(U p=rem;p;p&=p-1){
     B cand=opts[__builtin_ctzll(p)]&live;
     if(!cand)return;
     int score=size128(cand&freeArc)*8+size128(cand);
     if(score<best)best=score,opt=cand;
   }
   while(opt){
     // First try arcs that use no new conflict, then maximise coverage.
     B pref=opt&freeArc;if(!pref)pref=opt;
     int k=first(pref),value=0;
     for(B p=pref;p;p&=p-1){
       int i=first(p),s=__builtin_popcountll(hit[i]&rem);
       if(s>value)value=s,k=i;
     }
     // Later branches need not consider a previously tried option.
     opt^=b(k);live^=b(k);
     int i=src[k],j=dst[k],h=H[j];
     if(h>=0&&H[h]==i)continue;
     int left=cost,old=F.size();
     bool good=true;
     for(B p=active&bad[k];p;p&=p-1){
       int f=edge[k]|edge[first(p)];
       if(stamp[f]==id||--left<0){good=false;break;}
       F.push_back(f);
     }
     if(good){
       H[i]=j;
       int was=got;
       B avail=live&~outgoing[i];
       B unspent=freeArc&~bad[k];
       if(!left)avail&=unspent;
       choose(rem&~hit[k],avail,unspent,active|b(k),used|bit(i),left);
       H[i]=-1;
       F.resize(old);
       if(steps<0||got==goal)return;
       // append may have saturated a row containing an earlier conflict.
       if(was!=got)for(int f:F)if(stamp[f]==id)return;
     }else F.resize(old);
   }
}
}
void search(int s,int used,int bound){
 assert(!s&&!used);
 using namespace arcPacking;
 if(bound==1)setup();
 choose(u(n)-1,b(arcs)-1,b(arcs)-1,0,0,bound);
}
