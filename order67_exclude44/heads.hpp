// A failed search retains the input. Recheck successes independently.
struct Screen {
    int *a, head[13], red[13]={}, budget=1500;
    std::vector<int> tri;
    int bit(int x){return 1<<x;}
    bool verify(){
        int r[13]={};
        for(int i=0;i<13;i++)if(head[i]>=0){
            int j=head[i];
            assert(j<13 && (a[i]&bit(j)));
            r[i]|=bit(j);r[j]|=bit(i);
        }
        for(int i=0;i<13;i++)for(int j=0;j<i;j++)if(a[i]&bit(j)){
            if(r[i]&bit(j)){assert(!(r[i]&r[j]));continue;}
            assert(!(a[i]&a[j]&~(r[i]|r[j])));
            if(head[i]>=0 && head[j]>=0){
                int f=bit(i)|bit(j)|bit(head[i])|bit(head[j]);
                assert(std::any_of(tri.begin(),tri.end(),[&](int t){return (t&f)==t;}));
            }
        }
        return true;
    }
    bool search(size_t s,int used){
        if(--budget<=0)return false;
        while(s<tri.size()){
            int m=tri[s],i=__builtin_ctz(m),j=__builtin_ctz(m&(m-1));
            if(!((red[i]|red[j])&m))break;
            s++;
        }
        if(s==tri.size())return verify();
        for(int p=tri[s]&~used;p;p&=p-1){
            int x=__builtin_ctz(p);
            for(int q=tri[s]^bit(x);q;q&=q-1){
                int y=__builtin_ctz(q);
                if(red[x]&red[y])continue;
                bool ok=true;
                for(int h=used&a[x]&~(a[y]|bit(y));h;h&=h-1){
                    int z=head[__builtin_ctz(h)];
                    if(!((a[x]|bit(x))&bit(z))){ok=false;break;}
                }
                if(!ok)continue;
                head[x]=y;red[x]|=bit(y);red[y]|=bit(x);
                if(search(s+1,used|bit(x)))return true;
                head[x]=-1;red[x]^=bit(y);red[y]^=bit(x);
                if(budget<=0)return false;
            }
        }
        return false;
    }
    bool run(int *g){
        a=g;
        std::fill(head,head+13,-1);
        for(int i=12;i>=0;i--)for(int j=0;j<i;j++)if(a[i]&bit(j))
            for(int h=a[i]&a[j]&(bit(j)-1);h;h&=h-1)
                tri.push_back(bit(i)|bit(j)|(h&-h));
        return search(0,0);
    }
};
