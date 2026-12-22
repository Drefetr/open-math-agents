// A second rank check by shortest odd cycle and signed components.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;
int h,s,A[10],prime[11],high,vmax[11];
int pc(int x){return __builtin_popcount(unsigned(x));}
int bit(int x){return __builtin_ctz(unsigned(x));}
int dim(int X,int F){
    // Each consistent connected component gives one free scalar.
    int unseen=X,n=0;
    while(unseen){
        int a=unseen&-unseen,b=0,q=a;
        while(q){
            int i=bit(q); q&=q-1;
            int opp=A[i]&X,eq=0;
            for(int w=A[i]&F;w;w&=w-1) eq|=A[bit(w)]&X;
            if((b>>i)&1)swap(eq,opp);
            q|=(eq|opp)&~(a|b);
            a|=eq;b|=opp;
        }
        n+=!(a&b);unseen&=~(a|b);
    }
    return n;
}
void evaluate(){
    int t=0;
    for(int i=0;i<h;i++){
        if(!A[i])return;
        t+=pc(A[i]);
    }
    for(int X=0;X<(1<<h);X++){
        int j=pc(X),I=((1<<h)-1)^X;
        if(h>7 && 8*t-16*h-10*j<=vmax[j])continue;
        int a=0,b=0,z=0,z0=0,F=0;
        for(int w=I;w;w&=w-1){
            int i=bit(w),c=pc(A[i]&X);
            a+=pc(A[i]&I); b+=c; z+=max(0,c-1);
            if(!(A[i]&I)){F|=1<<i; z0+=max(0,c-1);}
        }
        int l=dim(X,0),v=a+3*b-3*(h-j)-6*l;
        int w=8*v-11*z+22*(l-dim(X,I));
        vmax[j]=max(vmax[j],w-10*j); high=max(high,w-10*j);
        if(h<=7)prime[j]=max(prime[j],4*w-12*z0+24*(l-dim(X,F)));
    }
}
void chords(int i,int j){
    if(i>=h){ evaluate(); return; }
    if(j>=i){chords(i+1,s);return;}
    chords(i,j+1);
    if(!(A[i]&A[j])){
        A[i]|=1<<j; A[j]|=1<<i;
        chords(i,j+1);
        A[i]^=1<<j; A[j]^=1<<i;
    }
}
void extras(int i,int low){
    if(i==h){chords(s,s);return;}
    for(int m=low;m<(1<<s);m++){
        if(m&((m<<1)|(m>>(s-1))))continue;
        A[i]=m;
        for(int u=m;u;u&=u-1)A[bit(u)]|=1<<i;
        extras(i+1,m);
        for(int u=m;u;u&=u-1)A[bit(u)]^=1<<i;
    }
}
int main(){
    int expected[3][8]={{-160,-192,-160,-80,-40,0},{-128,-128,-96,-28,12,40,0},{-32,-32,32,88,128,168,80,0}};
    for(h=5;h<=10;h++){
        high=-1000; fill(vmax,vmax+11,-1000);
        fill(prime,prime+11,-1000);
        for(s=5;s<=h;s+=2){
            for(int i=0;i<s;i++) A[i]=(1<<((i+1)%s))|(1<<((i+s-1)%s));
            extras(s,0);
        }
        cout<<"h="<<h<<" max(star-10j)="<<high;
        if(h<=7)for(int i=0;i<=h;i++){
            assert(prime[i]==expected[h-5][i]);
            cout<<" "<<prime[i];
        }
        const int target[]={-40,-32,-8,24,72,120};
        assert(high==target[h-5]);
        if(h==9) assert(vmax[0]==56 && vmax[1]==54 && vmax[2]==68);
        if(h==10) assert(vmax[0]==96);
        cout<<" profile";
        for(int j=0;j<=h;j++)cout<<" "<<vmax[j];
        cout<<endl;
    }
}
