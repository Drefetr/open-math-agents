// Included after Row and before search in a temporary copy of Fibre.cpp.
struct TerminalLine {
    int branch, limit;
    array<Wide,18> v;
};
vector<TerminalLine> terminal[35][53];
int loadLines(const char* path){
    ifstream stream(path);
    assert(stream);
    int a,E,count=0;
    while(stream>>a>>E){
        TerminalLine t;
        stream>>t.branch>>t.limit;
        assert(stream && a>=27 && a<=34 && E>=38 && E<=52);
        for(auto& z:t.v)z=readPrice(stream);
        terminal[a][E].push_back(t);
        ++count;
    }
    assert(stream.eof() && count>0);
    return count;
}
struct Test {
    Wide base;
    const TerminalLine* row;
};
struct Partners {
    Wide lower[2]={0,0};
    vector<Test> tests;
    // Slot 0 assumes a common vertex. Slot 1 assumes there is none.
    int prepare(const Row& l,int c,int u,int m,int parity){
        int r=67-l.H-l.a;
        for(auto& t:terminal[l.a][l.E]){
            if(c>t.limit || (t.branch==3 && l.D!=52))continue;
            auto& w=t.v;
            Wide base=w[0]+w[1]*l.H+w[2]*l.D-w[3]*l.L+w[4]*c+w[5]*(r+m)
                +w[6]*(1-parity)+w[7]*r+w[8]*m+w[9]*u+w[10]*(l.e-l.E)+w[11]*c;
            Wide bound=base+(*min_element(w.begin()+12,w.begin()+17))*(l.H-m);
            if(t.branch<2)lower[0]=max(lower[0],bound);
            if(t.branch!=1)lower[1]=max(lower[1],bound);
            Wide top=base+(*max_element(w.begin()+12,w.begin()+17))*(l.H-m)+5*l.a*w[17];
            if(top>77*Wide(scale))tests.push_back({base,&t});
        }
        Wide best=l.E<=42?lower[0]:min(lower[0],lower[1]);
        return ceiling(best,scale);
    }
    bool passes(int E,int pure,int rich,const int* cnt,int x)const {
        Wide rhs=Wide(scale)*x;
        bool common=lower[0]<=rhs,other=E>42 && lower[1]<=rhs;
        for(auto& test:tests){
            auto& w=test.row->v;
            Wide v=test.base+pure*w[12]+w[17]*rich;
            for(int k=0;k<4;k++)v+=cnt[k]*(w[13+k]-w[12]);
            if(v<=rhs)continue;
            if(test.row->branch<2)common=false;
            if(test.row->branch!=1)other=false;
            if(!common && !other)return false;
        }
        return common||other;
    }
};
