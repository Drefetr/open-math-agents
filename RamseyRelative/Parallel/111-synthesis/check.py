"""Additional checks for the 111 synthesis. Run with Python 3.12 and the staged Parallel path."""
from itertools import combinations, combinations_with_replacement
import importlib.util
from pathlib import Path
import sys
from edge_floors import next_floors

if not __debug__:
    raise RuntimeError("Enable assertions")
par = Path(sys.argv[1]).resolve()


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, par/path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def verify_graphs():
    prev = module('previous','94-synthesis/check.py')
    data = (par/'104-deficit/sixty.txt').read_text().splitlines()
    adj = [0]*60
    for v, row in enumerate(data):
        i,*js = map(int,row.split())
        assert i==v and all(i<j<60 for j in js)
        for j in js:
            adj[i] |= 1<<j
            adj[j] |= 1<<i
    assert prev.audit(adj,12)==106246
    raw = (par/'104-deficit/sixtysix.txt').read_text().strip()
    assert raw[:4]=='~?@A'
    bits = ''.join(format(ord(x)-63,'06b') for x in raw[4:])
    adj = [0]*66
    for i,j in combinations(range(66),2):
        if bits[j*(j-1)//2+i]=='1':
            adj[i] |= 1<<j
            adj[j] |= 1<<i
    assert prev.audit(adj,13)==69092
    # Enumerate independent selections directly, charging each group on first use.
    sites = module('hundred','100-sites/check.py')
    for t in range(1,8):
        adj,w = sites.witness(t)
        assert len(adj)==w+4*t
        for i,x in enumerate(adj):
            assert not (x>>i)&1 and all(not x & adj[j] and (adj[j]>>i)&1
                                      for j in range(len(adj)) if (x>>j)&1)
            if i>=w:
                assert not x & (15<<(w+4*((i-w)//4)))
        best = [-1]*(1<<t)
        def visit(pool,r,used):
            best[used] = max(best[used],r)
            while pool:
                i = pool.bit_length()-1
                pool ^= 1<<i
                flag = 0 if i<w else 1<<((i-w)//4)
                visit(pool & ~adj[i],r+1,used|flag)
        visit((1<<len(adj))-1,0,0)
        assert all(v<=3+i.bit_count() for i,v in enumerate(best))
        print('Site profile',t,len(adj),'sites, gain',len(adj)-t)
    # Verify balanced and unequal requests using the two alternative protections.
    labels = '0123456789X'
    neighbours = ['356X','3469X','349X','0127','1258','049','017','368','47X','125','0128']
    rows = ['B-','U-','AR','WC','-T','AD','AT','BD','UC','BC','WD']
    hist = [0]*12
    for mask in range(2048):
        t = [i for i in range(11) if (mask>>i)&1]
        if any(labels[i] in neighbours[j] for i,j in combinations(t,2)):
            continue
        hist[len(t)] += 1
        a,b = ({rows[i][j] for i in t} for j in range(2))
        extra = len(t)-1-int(bool(a&set("AB")))-int(bool(b&set("CD")))
        if extra<=0:
            continue
        # Right T can be protected by site 4. If both W and T are
        # requested, the same protection works by the matched traces.
        left = set("AB")<=a and (("U" in a and "R" in b and 1 in t)
                                 or ("W" in a and "T" in b))
        right = set("CD")<=b and (("R" in b and "U" in a and 8 in t)
                                  or "T" in b and ("W" in a or 4 in t))
        if extra==1:
            assert left or right
        else:
            assert extra==2 and left and right and "W" in a and 4 in t
    assert hist[:6]==[1,11,35,40,15,1] and sum(hist[6:])==0
    print('Eleven sites',hist[:6])


def ceilings():
    f = [0]
    high = [0]
    for r in range(1,22):
        f = next_floors(r,f)
        if r in (5,6,8):
            f[{5:14,6:19,8:30}[r]] = {5:20,6:37,8:81}[r]
        high.append(len(f)-1)
    print('Order ceilings',high)
    return high


def pruned():
    # A charged group of marked neighbours has <= r-4 points in
    # the non-bipartite case. Check z <= 2 alpha + r-12 for r>=14.
    for r,s,gap,upper in [(13,2,0,65),(14,1,0,79),(15,0,0,94),(16,0,1,109)]:
        C = [0,2,5,8]+[2*a+max(2,r-12) for a in range(4,10)]
        for z in range(r-3):
            alpha = sum(z>=cut for cut in [1,3,6,9])
            assert z <= 2*alpha+max(2,r-12)
        discounts = []
        for d in range(8,r+1):
            saving = min((2*r-4)*r+16*(r-d)-(2*r-6)*d-d*C[r+1-d-j]
                         -(2*r+6)*j for j in range(r-d+1))
            assert saving>=s*(r-d)-gap
            discounts.append(saving)
        price = 2*r*r-4*r-12-s*(r-8)+gap
        assert 4*(upper+1)>=price and (11-s)*16>(8+s)*r
        print('Pruned rank',r,'discounts',discounts,'ceiling with one exception',upper)
    for a in range(17,21):
        B = 3*a+9
        u = a-B//5
        p = 2*B-6*a-u
        Q = lambda d: 1+(d-1)**2//4
        assert all(3*B>7*a+3*u-10+Q(7+p-b)+Q(b)+4*(b>=6) for b in range(5,p+1))
    print('Mark losses at orders 17 through 20 verified')


def numerics():
    high = ceilings()
    L = [0,2,5,8,13,17,22,27,35,39,45,52,60,66,73,81,91,97,105,0,121,0,0,150,
         159,0,176,0,193,200,210,220]+[0]*33
    P = [0]*len(L)
    for i in range(4,len(L)):
        P[i] = L[i-1]+4
        for a in range(1,i//2+1):
            b = i-a
            if b>=3:
                P[i] = max(P[i],L[a]+L[b]+a+1)
            if P[a] and P[b]:
                P[i] = max(P[i],P[a]+P[b]+a+2)
            if b-1>=a>=3:
                L[i] = max(L[i],L[a]+L[b-1]+a+6)
        L[i] = max(L[i],P[i],L[i-3]+13 if i>=6 else 0,L[i-12]+77 if i>=24 else 0)
    print('Achievable',L)
    assert all(L[b+13]-14-high[b]>71 for b in range(13,18))
    assert L[31]-14-133>71  # strengthened M(18), 106 Verification
    U = high[:]
    U[9:17] = [25,36,48,59,65,79,94,109]
    def g(w):
        return min(9*w+14,10*w+9,11*w+4,12*w+1,13*w+1,14*w)
    for k in (2,4,8,16):
        print('Basic floor',k,k+k//2+sum(g(i.bit_count()) for i in range(k)))
    # a2>=21 pays 6+42+25. For smaller a2, the leading term
    # a1+d1 >= max(13,a2), with no bound on a0 or a1.
    d = lambda i: max(0,L[i]-U[i])
    rows = []
    for z,y in combinations_with_replacement(range(9,21),2):
        prepared = 6+max(13,y)+y+d(y)+2*z+d(z)
        fresh = 5+max(13,y)+y+z+L[y+z]-U[y]-U[z]
        rows.append((max(prepared,fresh),z,y))
    assert min(rows)[0]==69
    print('Four components',len(rows),'pairs, tight lower tests',[(z,y) for n,z,y in rows if n==69])
    for b,i,c,a in [(4,7,14,18),(5,12,23,34),(6,20,38,60),(7,30,59,89),(7,31,58,90)]:
        gain = lambda j: L[j]+min(j,c-j)+1
        assert gain(i)>=(b+1)*i
        assert max((b+4)*j-gain(j)-1 for j in range(1,i))<=a
        print('Packing',b,'cap >=',c,'prefix',i,'ceiling',a)


if __name__ == '__main__':
    pruned()
    numerics()
    verify_graphs()
