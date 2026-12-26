"""Exact rational counterprofiles and separation of the entire offset family."""
from fractions import Fraction as Q
from cert import payment, Z, terms, offset, types, reverse, bill

def columns(params,s,k,i,offsets):
    """One primal column per host row or terminal degree, and the RHS."""
    C,n,q,beta,tight = params
    l,j,B = q+k,k+1,beta+8*k
    if i is None:
        P = Q(payment(C,q,beta,s,k),l)
        return [s,n-s,0,0,2*(n-s),2*(s-j),P,P-(4*C-16)*s+16*j,
                0,B,3*B,0,0]+[0]*len(offsets)
    if len(i)==2:
        a,d = i
        return [0,0,0,0,1-a,a,-d,-2*a*d,-Z(C,n-j,d),0,0,0,0]+[0]*len(offsets)
    W,M,E,F,G,H,U,V,X = terms(C,n,s,i)
    cost = Q(2*j*M+2*(q-1)*E,l)
    return [i[0],1-i[0],U,V,0,0,W+cost,cost-2*E-2*X*tight,0,E,F,G,H]+[
        offset(C,n,s,i,p) for p in offsets]

def read(prof):
    params,s,k = prof["params"],prof["s"],prof["k"]
    weights = [(tuple(row),Q(weight)) for row,weight in prof["weights"]]
    return params,s,k,weights

def slacks(prof,offsets=()):
    params,s,k,weights = read(prof)
    C,n,q,beta,tight = params
    assert q<=q+k<=s<=n and beta>=8 and C>=14 and q>=2
    allowed = set(types(C))|{(a,d) for a in [0,1] for d in range(C+1)}
    lhs = [-Q(r) for r in columns(params,s,k,None,offsets)]
    for row,mass in weights:
        assert mass>0 and row in allowed
        lhs = [x+mass*y for x,y in zip(lhs,columns(params,s,k,row,offsets))]
    return lhs

def one_direction(prof,rev):
    """For each subset, return a most violated four-channel offset, if any."""
    params,s,k,weights = read(prof)
    C = params[0]
    if rev: s = params[1]-s
    supply = [[] for _ in range(4)]
    src = []
    for row,mass in weights:
        if len(row)==2: continue
        L,z,b,a,w = reverse(row) if rev else row
        h,o = b-a,z-w
        if h: supply[1-L].append((2*a-2*(a==0),h*mass))
        if o: supply[3-L].append((2*a+w,o*mass))
        if not L:
            src.append([mass*i for i in (4*(s-a-w)+w-bill(C,z+b,b),a,h,w,o)])
    for S in supply: S.sort(reverse=True)
    def fill(channel,requested):
        if not channel:
            assert not requested
            return 0,0
        price = 0
        for value,available in channel:
            used = min(available,requested)
            price += used*value
            requested -= used
            if not requested: return value,price
        raise ArithmeticError("unbalanced incidence")
    def subsets(i,vector):
        if i==len(src):
            yield vector
            return
        yield from subsets(i+1,vector)
        yield from subsets(i+1,[a+b for a,b in zip(vector,src[i])])
    bad = {}
    for demand,*request in subsets(0,[Q(0)]*5):
        p,values = zip(*(fill(chan,count) for chan,count in zip(supply,request)))
        violation = demand-sum(values)
        p = (rev,*p)
        if violation>0: bad[p] = max(bad.get(p,0),violation)
    return sorted(bad.items(),key=lambda item:-item[1])

def separate(prof):
    return sorted(one_direction(prof,0)+one_direction(prof,1),key=lambda t:-t[1])

def check_failure(prof):
    lhs = slacks(prof)
    assert not any(lhs[:6]) and min(lhs[6:])>=0, lhs
    bad = separate(prof)
    assert not bad, bad[:2]
    # A common amount by which the scalar payment can increase while this
    # particular profile remains feasible. No claim of graph realisability.
    return min(lhs[6:8])*(prof["params"][2]+prof["k"])
