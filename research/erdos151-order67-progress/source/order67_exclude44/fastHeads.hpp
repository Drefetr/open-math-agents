#pragma once
// Include after heads.hpp. Every success uses the ordinary Screen verifier.
// If the search or its mask widths are exhausted the graph survives.
struct FastHeads : Screen {
    using U = unsigned long long;
    using B = __uint128_t;
    static B arcBit(int k){return B(1)<<k;}
    static U triBit(int k){return U(1)<<k;}
    static int first(B x){
        return U(x) ? __builtin_ctzll(U(x)) : 64 + __builtin_ctzll(U(x>>64));
    }
    static int size(B x){
        return __builtin_popcountll(U(x))+__builtin_popcountll(U(x>>64));
    }
    B options[64], incompatible[128];
    int tail[128], tip[128];
    U hit[128];

    bool solve(U todo, B live){
        if(!todo)return verify();
        if(--budget<=0)return false;
        // The triangle with fewest choices is often forced or impossible.
        B opt=0;
        int best=7;
        for(U p=todo;p;p&=p-1){
            B z=options[__builtin_ctzll(p)]&live;
            if(!z)return false;
            int s=size(z);
            if(s<best)best=s,opt=z;
        }
        while(opt){
            // Prefer a red arc that settles several remaining triangles.
            int k=-1, value=-1;
            for(B p=opt;p;p&=p-1){
                int i=first(p),s=__builtin_popcountll(hit[i]&todo);
                if(s>value)value=s,k=i;
            }
            // A solution using k is considered on the first such branch.
            opt^=arcBit(k);
            live^=arcBit(k);
            int i=tail[k],j=tip[k],h=head[j];
            if(h>=0&&head[h]==i)continue; // directed red triangle
            head[i]=j;
            if(solve(todo&~hit[k],live&~incompatible[k]))return true;
            head[i]=-1;
            if(budget<=0)return false;
        }
        return false;
    }
    bool run(int *g){
        a=g;
        tri.clear();
        std::fill(head,head+13,-1);
        B out[13]={},in[13]={};
        int arc[13][13],n=0,m=0;
        for(int i=0;i<13;i++)for(int p=a[i];p;p&=p-1){
            int j=__builtin_ctz(p);
            if(!(a[i]&a[j]))continue;
            if(n==127)return false;
            tail[n]=i;tip[n]=j;hit[n]=0;arc[i][j]=n;
            out[i]|=arcBit(n);in[j]|=arcBit(n);n++;
        }
        for(int i=0;i<13;i++){
            B allow=in[i];
            for(int p=a[i];p;p&=p-1)allow|=in[__builtin_ctz(p)];
            for(B p=out[i];p;p&=p-1){
                int t=first(p),j=tip[t];
                // With i->j chosen, an adjacent tail h not joined to j
                // must point to i or to a neighbour of i. Exclude h=j.
                B z=0;
                for(int q=a[i]&~(a[j]|bit(j));q;q&=q-1)z|=out[__builtin_ctz(q)];
                incompatible[t]=out[i]|(z&~allow);
                if(j>=i)continue;
                for(int q=a[i]&a[j]&(bit(j)-1);q;q&=q-1){
                    int k=__builtin_ctz(q);
                    if(m==63)return false;
                    tri.push_back(bit(i)|bit(j)|bit(k));
                    B o=arcBit(t)|arcBit(arc[j][i])|arcBit(arc[i][k])
                       |arcBit(arc[k][i])|arcBit(arc[j][k])|arcBit(arc[k][j]);
                    for(B s=o;s;s&=s-1)hit[first(s)]|=triBit(m);
                    options[m++]=o;
                }
            }
        }
        return solve(triBit(m)-1,arcBit(n)-1);
    }
};
