// Reuse the fixed-set recursion with new thresholds on 39 vertices.
#define main prior27
#include "Weight27.cpp"
#undef main
#include <cstdlib>
int main(int argc,char **argv) {
    assert(argc==2);
    int f=std::atoi(argv[1]);
    assert(8<=f && f<=10);
    floor_at[5]=f;
    floor_at[6]=f+5;
    prepare();
    int target=(f==10?106:f==9?102:99);
    for(int a=0;a<=13;a++) for(int b=0;a+b<=13;b++)
    for(int c=0;a+b+c<=17;c++) for(int d=0;d+a+b+c<=39;d++){
        int t=39-a-b-c-d, k=b+2*c+3*d+4*t;
        if(k>target) continue;
        Row p{a,b,c,d};
        if(!possible(p,0,0)) continue;
        std::cout<<"H "<<k<<" "<<a<<" "<<b<<" "<<c<<" "<<d<<" "<<t<<"\n";
        if(f==10 && k==104 && !t)
            visit(p,0,0,2,[](const Option&r){assert(r.h[2]%2==1);});
        if(f==8 && k==98)
            visit(p,0,0,1,[](const Option&r){
                assert(cheapest(r.h,r.size[15])<14+r.size[15]);
            });
    }
}
