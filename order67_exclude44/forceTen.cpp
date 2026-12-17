#define CORNER_LIB
#define NINE7
#include "corner8.cpp"
int main(int argc,char**argv){
 assert(argc==3);load8(argv[1]);budget=atoi(argv[2]);
 int e;
 while(cin>>e){
    assert(e==36);
    for(int i=0;i<12;i++)assert(cin>>a[i]);
    int mask=0;
    for(int i=0;i<12;i++)if(pc(a[i])==7&&!corner(i))mask|=bit(i);
    cout<<mask;
    for(int i=0;i<12;i++)cout<<" "<<a[i];
    cout<<"\n";
 }
}
