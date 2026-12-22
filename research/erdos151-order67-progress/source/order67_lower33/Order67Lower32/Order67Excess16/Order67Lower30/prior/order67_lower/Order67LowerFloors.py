"""Replay the three elementary improvements and scalar propagation.

Only external starting inputs are Theorem 2 and Table 5 of Goedgebeur and
Radziszowski (2013), Electronic J. Combinatorics 20(1) #P30,
https://doi.org/10.37236/2824 . Table 9 is independently recomputed below.
See Order67LowerFloors.md for the short graph arguments.
"""
if not __debug__:
    raise SystemExit("Run with assertions enabled")
# T_s denotes the lower bound when the independence number is at most s.
PUBLISHED_9 = dict(enumerate((58,66,73,81,90,99,107,117,128,139,151,161,172),29))
PUBLISHED_12 = dict(enumerate((84,91,97,104,112,120,128,136,146,157,167,177,189,
                               200,212,223,234,247,260,275,289,303,319,334,350,
                               365,381,398),40))

def base(s,n):
    return max(0,n-s,3*n-5*s,5*n-10*s,6*n-13*s)

def scalar(previous,s,n):
    # Pairs (d, d² + T_{s−1}(n−1−d)) for all possible degrees.
    pairs=[(d,d*d+previous[n-1-d]) for d in range(s+1) if n-1-d in previous]
    if not pairs:
        return s*n+1
    best=base(s,n)
    for a in range((n+1)//2):
        c=min(v-a*d for d,v in pairs)
        best=max(best,(n*c+n-2*a-1)//(n-2*a))
    return best

def propagate(updates):
    T={9:{n:max(base(9,n),PUBLISHED_9.get(n,0)) for n in range(42)}}
    for s in range(10,14):
        row=T[s]={0:0}
        for n in range(1,68):
            bound=max(scalar(T[s-1],s,n),updates.get((s,n),0))
            if 2*bound>s*n:
                break
            row[n]=bound
    return T

def check(T):
    assert T[12] | PUBLISHED_12 == T[12]
    assert all(T[12][n]==b for n,b in PUBLISHED_12.items())
    # A rank-s graph on n vertices with e edges has sum of these
    # nonnegative degree charges bounded by the given budget.
    def charges(s,n,e,a,c,budget):
        assert T[s][n]==e
        assert (n-2*a)*e-n*c==budget
        result={d:d*d+T[s-1][n-1-d]-a*d-c for d in range(s+1)
                if n-1-d in T[s-1]}
        assert min(result.values())>=0
        return result

    C=charges(10,39,117,2,105,0)
    assert {d for d in C if C[d]==0}=={5,6}
    assert 2*117==6*39
    C=charges(11,47,167,7,117,12)
    assert all(C[d]>=5*(7-d) for d in C)
    assert all(6*d+5>167-T[10][46-d] for d in C if d<7)
    assert [167-T[10][46-d] for d in (7,8)]==[50,58]
    assert 2*167-7*47==5
    assert 167-50==T[10][39]
    assert (5*6,42-5*6)==(30,12)

    C=charges(11,44,138,5,106,28)
    assert all(C[d]>=16 for d in C if d<=3)
    C=charges(12,51,177,3,156,9)
    assert all(C[d]>=3*(d-7) for d in C)
    assert 7*51-2*177+9//3==6
    assert all(6*d+1>177-T[11][50-d] for d in C if d<6)
    assert 177-T[11][44]==39

    C=charges(11,49,191,5,152,1)
    assert all(C[d]>1 for d in C if d<7)
    C=charges(12,58,260,5,215,10)
    assert all(C[d]>=2*(d-9) for d in C)
    assert 9*58-2*260+10//2==7
    assert all(8*d+2>260-T[11][57-d] for d in C if d<8)
    assert 260-T[11][49]==69

def improved():
    original=propagate({})
    check(original)
    rows=propagate({(11,47):168,(12,51):178,(12,58):261})
    assert {n:v for n,v in rows[12].items() if v>original[12][n]}=={51:178,56:235,58:261}
    assert [rows[13][n] for n in range(57,68)]==[208,219,231,243,256,268,281,295,308,322,335]
    return rows

def compare(T):
    for n in range(57,68):
        f=[2*(p*p+T[12][n-1-p])-n*p for p in range(14)]
        drops=[f[p]-f[p+1] for p in range(13)]
        assert min(drops)>0 and drops==sorted(drops,reverse=True)
        g=[f[w//2]+f[(w+1)//2] for w in range(27)]
        for p in range(14):
            for q in range(14):
                for w in range(p+q,27):
                    assert f[p]+f[q]>=g[w]+min(drops)*(w-p-q)
        print(n,T[13][n],min(drops),*f)

if __name__=="__main__":
    rows=improved()
    print("n T13(n) minimum_drop f_n[0..13]")
    compare(rows)
