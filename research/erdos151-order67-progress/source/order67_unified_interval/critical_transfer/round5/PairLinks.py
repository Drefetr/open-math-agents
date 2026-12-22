"""Additional light-edge compatibility, at fixed upper bounds on large degrees."""
from itertools import permutations
from functools import cache

if not __debug__:
    raise RuntimeError("Assertions required")
pc=int.bit_count

def bits(q):
    while q:
        b=q & -q
        yield b.bit_length()-1
        q^=b

def data(src,raw,m):
    seeds=[list(map(int,line.split())) for line in open(src)]
    for line in open(raw):
        M,n,f=map(int,line.split())
        if M!=m:continue
        d,*a=seeds[n]
        h=a[d]
        yield n,d,tuple(a[:d]),h,f

# At an edge xz of two eights, test each common centre v in turn.
def test(g,h,f,z,centre,D):
    d=len(g)
    neighbourhood=g[centre]
    u=((1<<d)-1)^neighbourhood^(1<<centre)
    common=g[z]&u
    lost=0
    while True:
        old=lost
        for i in bits(u&~lost):
            threshold=D-8 if f>>i&1 else h>>i&1
            if pc(g[i]&lost)+(common>>i&1)>=threshold:
                lost|=1<<i
        if lost==old:
            return pc(lost),pc(lost&common)

def types(row,D):
    n,d,g,h,f=row
    for z in bits(255^h):
        assert g[z]&~h==0
        yield tuple(sorted((int(f>>i&1),*test(g,h,f,z,i,D)) for i in bits(g[z])))

@cache
def compatible(a,b):
    if len(a)!=len(b):return False
    for p in permutations(b):
        if all(i==j and x+y-min(u,v)<=5-i
               for (i,x,u),(j,y,v) in zip(a,p)):
            return True
    return False
