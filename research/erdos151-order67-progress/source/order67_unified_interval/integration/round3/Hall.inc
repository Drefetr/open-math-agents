// (a,t,beta,s,g,rhs,zeroOnly) from the exact Python verifier.
vector<array<I,6>> hallRows[35];
map<array<int,6>,vector<array<int,6>>> queries;
ofstream point;
int fixedM=-1, fixedAA=-1;
void loadHall(const char *prices,const char *input,const char *output){
    ifstream lines(prices),q(input);
    point.open(output);
    assert(lines && q && point);
    int a;
    while(lines>>a){
        array<I,6> w;
        for(auto &v:w)lines>>v;
        assert(lines && 25<=a && a<=34);
        hallRows[a].push_back(w);
    }
    array<int,6> key,params;
    while(q>>key[0]){
        for(int j=1;j<6;j++)q>>key[j];
        for(auto &v:params)q>>v;
        assert(q);
        queries[key].push_back(params);
    }
    assert(lines.eof() && q.eof());
}
bool hallOK(int a,int e,int b,int u,int c){
    for(auto [t,beta,s,g,rhs,zeroOnly]:hallRows[a]){
        if(zeroOnly && b)continue;
        if(Wide(t)*e+Wide(beta)*b+Wide(s)*u+Wide(g)*c>rhs)return false;
    }
    return true;
}
