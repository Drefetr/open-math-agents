// Exact replay from the original matched text (no imported binary masks).
#include <bits/stdc++.h>
using namespace std;
using Hist = array<int,5>;
using Key = array<int,4>;
using Mask = uint64_t;
using Int = int64_t;
constexpr int U=1<<20;
struct Row { int a,tok[12]; Mask valid; };
struct Inc {
    int a,b,h,s,r;
    Hist counts;
    Mask offer,pass;
};
int digit(int x,int i){return (x>>(4*i))&15;}
int weight(int h){int p=0;for(int i=0;i<5;i++)p+=digit(h,i);return p;}

int main(int argc,char**argv){
    assert(argc==4);
    const int M=stoi(argv[1]);
    assert(M==125 || M==126);
    ifstream pop("Populations.csv"),in(argv[2]),prices(argv[3]);
    assert(pop && in && prices);
    map<int,int> ids;
    vector<Hist> n;
    string line;getline(pop,line);
    while(getline(pop,line)){
        replace(line.begin(),line.end(),',',' ');
        istringstream f(line);
        int m,j;Hist p;
        f>>m>>j;for(int&x:p)f>>x;
        assert(f);
        if(m!=M)continue;
        assert(!ids.count(j));
        ids[j]=n.size();n.push_back(p);
    }
    assert(n.size()==(M==125?8:49));
    Mask all=(Mask(1)<<n.size())-1, enough[5][25]={};
    for(int j=0;j<int(n.size());j++)
      for(int i=0;i<5;i++)for(int v=0;v<=n[j][i];v++)enough[i][v]|=Mask(1)<<j;

    vector<Row> rows;
    vector<Inc> inc;
    map<array<int,3>,vector<int>> groups;
    map<array<int,3>,int> index;
    int d;size_t raw=0;
    while(in>>d){
        raw++;
        assert(8<=d && d<=12);
        Row row{};row.a=d-8;
        Hist nb{}; int s=0,t2=0,code=0;
        for(int i=0;i<d;i++){
            int x;in>>x;assert(in && x>=0);
            int b=x/100/U,h=x/100%U;
            assert(b<=4 && weight(h)>=2 && weight(h)<=min(d-4,b+4));
            nb[b]++;s+=b;t2+=weight(h);code+=1<<(4*b);
            row.tok[i]=x;
        }
        assert(t2%2==0);
        int t=t2/2;
        if(M==126){
            if(t<=d)continue;
            if(d==9 && s>=16)continue;
            if(d==10 && (s>=15 || (s==14 && t>=13 && nb[0])
                               || (s>=13 && t>=15)))continue;
            if(d==11 && s>=10 && t+s>29)continue;
        }
        row.valid=all;
        for(int i=0;i<5;i++)row.valid&=enough[i][nb[i]+(row.a==i)];
        if(!row.valid)continue;
        for(int i=0;i<d;i++){
            int x=row.tok[i],b=x/100/U,h=x/100%U;
            auto [it,inserted]=index.emplace(array<int,3>{row.a,x,code},inc.size());
            if(inserted){
                groups[{row.a,b,h}].push_back(it->second);
                inc.push_back({row.a,b,h,x/10%10,x%10,nb,0,0});
            }
            row.tok[i]=it->second;
        }
        rows.push_back(row);
    }
    assert(in.eof() && raw==(M==125 ? 1305134 : 1661872));
    for(;;){
        for(auto &u:inc)u.offer=u.pass=0;
        for(auto &w:rows)for(int i=0;i<w.a+8;i++)inc[w.tok[i]].offer|=w.valid;
        for(auto &u:inc)if(u.offer){
            for(int j:groups[{u.b,u.a,u.h}]){
                auto &v=inc[j];
                if(u.s<v.r || v.s<u.r)continue;
                Mask both=u.offer&v.offer&~u.pass;
                if(!both)continue;
                for(int k=0;k<5;k++){
                    int need=u.counts[k]+v.counts[k]-digit(u.h,k);
                    assert(need>=0 && need<25);
                    both&=enough[k][need];
                }
                u.pass|=both;
                if(u.offer==u.pass)break;
            }
        }
        bool changed=false;
        Mask seen[5]={};
        size_t pos=0,pairs=0;
        for(auto w:rows){
            Mask old=w.valid;
            for(int i=0;i<8+w.a;i++)w.valid&=inc[w.tok[i]].pass;
            if(w.valid!=old)changed=true;
            if(w.valid){
                rows[pos++]=w;
                pairs+=__builtin_popcountll(w.valid);
                seen[w.a]|=w.valid;
            }
        }
        for(int k=0;k<5;k++)assert(seen[k]==enough[k][1]);
        rows.resize(pos);
        cerr<<M<<" matched rows "<<pos<<" incidences "<<pairs<<endl;
        if(!changed)break;
    }
    Mask proved=0;
    while(getline(prices,line)){
        istringstream f(line);
        int mode,len,num;f>>mode>>len>>num;
        assert(f && mode>=0 && mode<=3 && len>0 && num>0);
        Mask targets=0;
        for(int a=0;a<num;a++){
            int id;f>>id;assert(f && ids.count(id));
            targets|=Mask(1)<<ids.at(id);
        }
        assert(!(proved&targets) && __builtin_popcountll(targets)==num);
        map<Key,Int> table;
        while(len--){
            Key key;Int p;for(int&k:key)f>>k;f>>p;
            assert(f && p>=-1000000000000LL && p<=1000000000000LL);
            assert(key[3]>=0 && (!key[3] || p>=0));
            assert(table.emplace(key,p).second);
        }
        string tail;assert(!(f>>tail));
        Int price=table[{-3,0,0,1}];
        vector<Int> value;
        for(const auto&u:inc){
            int a=u.a,b=u.b,h=u.h,z=weight(h);
            if(mode==1)h=z;
            if(mode==2)h=z+16*(h%16);
            if(mode==3)h=z+16*(h%256);
            Int v=price*(z-3);
            if(a<b)v+=table[{a,b,h,0}];
            if(a>b)v-=table[{b,a,h,0}];
            for(int k=1;k<=u.s;k++)v+=table[{a,b,h,k}];
            for(int k=1;k<=u.r;k++)v-=table[{b,a,h,k}];
            value.push_back(v);
        }
        constexpr Int low=-(Int(1)<<60);
        Int best[49][5];
        for(auto&row:best)fill(row,row+5,low);
        for(auto&w:rows){
            Mask need=w.valid&targets;
            if(!need)continue;
            Int score=0;
            for(int i=0;i<w.a+8;i++)score+=value[w.tok[i]];
            for(;need;need&=need-1){
                auto&b=best[__builtin_ctzll(need)][w.a];
                b=max(b,score);
            }
        }
        for(auto [id,j]:ids)if(targets>>j&1){
            Int sum=-6*price;
            for(int k=0;k<5;k++)if(n[j][k]){
                assert(best[j][k]!=low);
                sum+=n[j][k]*best[j][k];
            }
            cout<<M<<","<<id<<","<<sum<<endl;
            assert(sum<0);
        }
        proved|=targets;
    }
    cerr<<"proved "<<__builtin_popcountll(proved)<<" / "<<n.size()<<endl;
    assert(proved==all);
}
