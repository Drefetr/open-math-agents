// Reuse the round-three parser and pairing tables. Its renamed standalone
// driver is never called. Suppress the warning about implicit return in main.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main earlier_main
#include "../round3/AuditCascade.cpp"
#undef main
#pragma GCC diagnostic pop
#include <iostream>
#include <set>
using namespace std;
// Additional omissions allowed beyond the root.
int lim;
int allowance4(const Input& a, int weight, int deleted) {
    int contacts=0, z=sizeOf(deleted);
    if (!z) return 9;
    for (int i=0; i<a.d; ++i) if (has(deleted,i))
        contacts += (has(a.heavy,i) ? 8 : 7)-sizeOf(a.adjacent[i]);
    int largest=-1;
    for (int r=0; r+z<=lim; ++r)
        if (contacts+(r==1)<=weight+r*z) largest=r;
    return largest;
}
bool build4(const Input& a, int large, int weight, Candidate& row) {
    int small=a.universe() ^ large;
    int nines=small & a.heavy;
    array<int,9> base, forced;
    base.fill(9);
    forced.fill(9);
    for (int path:a.paths) {
        Components c(a,small & ~path);
        int r=allowance4(a,weight,c.lost);
        if (r<0) return false;
        for (int i=0; i<a.d; ++i) {
            if (has(c.lost,i)) base[i]=min(base[i],r);
            else if (has(nines,i) && c.part[i]) {
                int alternative=allowance4(a,weight,c.lost | c.part[i]);
                forced[i]=min(forced[i],alternative);
            }
        }
    }
    row={a.d,sizeOf(a.heavy),sizeOf(large),0,a.slack,0,{}};
    for (int i=0; i<a.d; ++i) {
        int g=a.adjacent[i];
        if (has(large,i)) {
            if (a.d==8 && sizeOf(g)==4 && !(g&a.heavy)) ++row.p;
            continue;
        }
        int outside=small & ~g & ~(1<<i);
        int need=sizeOf(Components(a,outside).lost);
        Incidence& e=row.edges[row.count++];
        // Encode the common set by its total, heavy and large counts.
        int common=(sizeOf(g)*6+sizeOf(g&a.heavy))*6+sizeOf(g&large);
        int here=2*(a.d-8)+a.weak[i];
        for (int w=0; w<2; ++w) {
            int there=2*int(has(nines,i))+w;
            e.direct[w]=16*common+4*here+there;
            e.reverse[w]=16*common+4*there+here;
            e.signature[w]=pairID(need,w ? min(base[i],forced[i]) : base[i]);
        }
    }
    return true;
}

struct Row {
    Candidate r;
    const Input *a;
    int f;
};
int main(int argc,char **argv){
    assert(argc==4 || (argc==5 && string(argv[4])=="free"));
    bool standalone=argc==5;
    ofstream oriented(argv[3]);
    ifstream src(argv[1]);
    auto seeds=parse(src);
    ofstream out(argv[2]);
    assert(out && oriented);
    for(int M:{112,113,114,115,116}){
        if(standalone && M>113)break;
        lim = array<int,5>{0,0,1,1,2}[M-112];
        vector<Row> rows;
        for(auto &a:seeds){
            for(int f=a.heavy;;f=(f-1)&a.heavy){
                int m=sizeOf(f)+sizeOf(a.heavy);
                if(!(a.forced & ~f) && m<=(standalone ? 2*M-208-(a.d-8) : 15)){
                    Candidate r;
                    if(build4(a,f,2*M-208-(a.d-8)-m,r)){
                        bool ok=true;
                        if(a.d==8)for(int i=0;i<8;i++)if(has(a.heavy,i)){
                            int need=sizeOf(Components(a,(255^a.adjacent[i]^(1<<i))&~f).lost);
                            if(need>6-(has(f,i)?2:1))ok=false;
                        }
                        if(ok)rows.push_back({r,&a,f});
                    }
                }
                if(!f)break;
            }
        }
        cerr<<"M="<<M<<" rows="<<rows.size()<<"\n";
        vector<int> live;
        for(int i=0;i<int(rows.size());i++)live.push_back(i);
        for(;;){
            array<Word,16*216> table{};
            for(int id:live){
                auto &x=rows[id].r;
                for(int j=0;j<x.count;++j){
                    auto &e=x.edges[j];
                    for(int w=0;w<2;w++)table[e.direct[w]] |= pairs.give[e.signature[w]];
                }
            }
            size_t kept=0;
            for(int id:live){
                auto &x=rows[id].r;
                bool ok=true;
                for(int j=0;j<x.count;++j){
                    auto &e=x.edges[j];
                    if((table[e.reverse[0]]&pairs.accept[e.signature[0]])||
                       (table[e.reverse[1]]&pairs.accept[e.signature[1]]))continue;
                    ok=false;break;
                }
                if(ok)live[kept++]=id;
            }
            if(kept==live.size())break;
            live.resize(kept);
        }
        map<pair<int,int>,int> dist;
        set<vector<int>> unique;
        for(int id:live){
            auto &x=rows[id];
            auto &a=*x.a;
            int f=x.f;
            oriented<<M<<' '<<(x.a-seeds.data())<<' '<<f<<'\n';
            dist[{a.d,a.d-x.r.h}]++;
            vector<int> rec={M,a.d};
            for(int i=0;i<a.d;i++){
                int g=a.adjacent[i];
                int label=1000*(has(a.heavy,i)+has(f,i))+100*sizeOf(g)+10*sizeOf(g&a.heavy)+sizeOf(g&f);
                rec.push_back(label);
            }
            sort(rec.begin()+2,rec.end());
            unique.insert(rec);
        }
        for(auto &row:unique){for(int i:row)out<<i<<' ';out<<'\n';}
        cerr<<"    "<<live.size()<<" "<<unique.size()<<"\n";
        for(auto &[k,n]:dist)cerr<<" "<<k.first<<"/"<<k.second<<"="<<n;
        cerr<<'\n';
    }
}
