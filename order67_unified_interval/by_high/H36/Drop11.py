"""H36-D11. Eleven-vertex drop and F22 path test."""
from Check20 import DIGEST, SEEDS, Path, gain, product, sha256, sys, tempfile, subprocess

PRICE=[
    (0, 0, 0, 9091, 0, 0, 0, 0, 0, 0),
    (-76667, 10000, 0, 0, 7500, 0, 0, 20417, 3333, 0),
    (-60548, 10369, -15003, 0, 8059, 0, 0, 18689, 6682, 16334),
    (-77899, 10619, -7325, 0, 8916, 5435, 0, 18307, 5184, 15940),
    (-116080, 12933, -5171, 0, 9778, 5984, 0, 16712, 5832, 24114),
    (-137080, 16057, -2751, 0, 10393, 10586, 3970, 18941, 3687, 20785),
    (-125374, 8042, -8354, 0, 13965, 6359, 0, 22569, 7045, 21072),
    (-103261, 4076, -14674, 0, 14674, 5047, 0, 20109, 11957, 22826),
    (-125514, 3622, -20000, 0, 13514, 5432, 0, 20703, 16216, 27243),
    (-152941, 2941, -23529, 0, 0, 5882, 0, 23529, 17647, 29412),
    (0, 0, -25000, 0, 0, 6250, 0, 0, 206250, 31250),
    (0, 0, 0, 6667, 0, 0, 0, 0, 0, 0),
]

def columns(path):
    data=path.read_bytes().replace(b'\r\n',b'\n')
    assert sha256(data).hexdigest()==DIGEST
    local={}
    S=set()
    for line in data.splitlines():
        d,*a=map(int,line.split())
        G,m=tuple(a[:d]),a[d]
        assert d in (8,9)
        if d==8:
            assert m.bit_count()>=2
            if m.bit_count()==2: assert not G[(m&-m).bit_length()-1]&m
        if G not in local:
            e=[0]
            for i in range(1,1<<d):
                t=i&-i
                e.append(e[i^t]+(G[t.bit_length()-1]&i).bit_count())
            local[G]=e
        e=local[G]
        for i,v in enumerate(e):
            H=m&i
            L=i^H
            S.add((d,L.bit_count(),H.bit_count(),e[L],v-e[L]-e[H],e[H]))
    for k in range(11):
        for p in range(k+1):
            l=k-p
            for a in range(1+l*l//4):
                for b in range(1+p*p//4):
                    for c in range(1+min(l*p,4*l-2*a,k*k//4-a-b)):
                        S.add((10,l,p,a,c,b))
    return S

def test(path):
    S=columns(path)
    assert len(PRICE)==12
    for h,Z in enumerate(PRICE):
        assert len(Z)==10 and min(Z[3:])>=0
        r=11-h
        best=[-10**18,-10**18]
        for d,l,p,a,c,b in S:
            light=d==8
            if p+(not light)>h or l+light>r: continue
            k=l+p
            v=2*k*k-2*(a+c+b)-11*k
            if light:
                charges=(p,c,2*b,v,(2*l-r)*l-2*a,0,0,(2*p-h)*l-c,l*p-r*p-c,p*p)
            else:
                charges=(-l,-2*a,-c,v,0,(2*p-h)*p-2*b,(2*l-r)*p-c,0,l*l,l*p-h*l-c)
            score=100000*(k-2*(d-8))-sum(x*y for x,y in zip(Z,charges))
            best[light]=max(best[light],score)
        bound=r*best[1]+h*best[0]
        assert 0<bound<6600000
        print('Heavy count, scaled upper bound:',h,bound)

def path_test():
    cases=[(2,16,6),(3,18,3),(3,20,6),(3,22,9)]
    for r,drop in enumerate((24,26,28,28,28,28,26,24),4):
        cases.append((r,drop,3*r))
    worst=[]
    for r,drop,S in cases:
        n=31 if r==11 else 30
        lower=760*(n-r-3)+312
        upper=max(1524*(22-drop+24-sum(K))+sum(gain(k,i) for i,k in zip((1,2,1),K))
                  for K in product(range(5,13),range(4,13),range(5,13))
                  if min(K)>=8-r and 24-sum(K)<=S
                  and not (r==2 and K[1]==6 and 6 in (K[0],K[2])))
        assert upper<lower,(r,drop,S,lower,upper)
        worst.append(lower-upper)
    print('Path rank, minimum positive gap:',min(worst))

if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        if len(sys.argv)>1:
            path=Path(sys.argv[1])
        else:
            path=Path(tmp)/'seeds'
            subprocess.run([sys.executable,'-B',str(SEEDS),str(path)],check=True)
        test(path)
    path_test()
