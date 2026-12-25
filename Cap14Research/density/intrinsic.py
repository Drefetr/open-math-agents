"""Independent standard-library replay of the two small-link prices.
Run from the repository root with Python 3.10+ and assertions enabled.
The default checks degree 8 and 9. Use --ten for the degree-10 check.
The optional --generate replaces that check's JSON transcript.
The optional --native compares the links to a local TenLinks.exe.
"""
from pathlib import Path
from functools import lru_cache
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from hashlib import sha256
import ast, json, re, sys, time
if not __debug__: raise SystemExit("assertions required")
src=Path('order67_lean')
here=Path(__file__).resolve().parent
def read(name):
    return (src/name).read_text(encoding='utf8')
def values(s):
    return tuple(ast.literal_eval(s))
def bits(m):
    if m.bit_length()>4096:
        for j,byte in enumerate(m.to_bytes((m.bit_length()+7)//8,'little')):
            while byte:
                n=byte&-byte
                yield 8*j+n.bit_length()-1
                byte-=n
        return
    while m:
        n=m&-m
        yield n.bit_length()-1
        m-=n
def powers(n):
    return range(1<<n)
def sets(n):
    return (1<<n)-1
def zeros(n):
    full=sets(1<<n)
    return tuple(full//(1+(1<<(1<<j))) for j in range(n))
def edges(g):
    return [(i,j) for i,j in combinations(range(len(g)),2) if g[i]>>j&1]
def count(g):
    return sum(r.bit_count() for r in g)//2
def forbid(g):
    # For each assignment to the root spokes, mark link edge words it extends.
    E=edges(g)
    even=zeros(len(E))
    blocked=sets(1<<len(E))
    for s in powers(len(g)):
        legal=sets(1<<len(E))
        for k,(i,j) in enumerate(E):
            if s>>i&1==s>>j&1:
                legal&=even[k] if s>>i&1 else ~even[k]
        blocked&=~legal
    return E,tuple(bits(blocked))
def minimal(forms):
    result=[]
    for f in sorted(set(forms),key=lambda z:(z.bit_count(),z)):
        assert f
        if not any(g&~f==0 for g in result):result.append(f)
    return tuple(result)

# After deleting the indicated vertices from a link, enumerate every possible
# colouring of the surviving link edges. Record its nonempty family of legal
# spoke assignments on the specified ordered visible coordinates.
def projection(g,removed,visible):
    assert len(set(visible))==len(visible) and not set(visible)&set(removed)
    labels=list(visible)+sorted(set(range(len(g)))-set(removed)-set(visible))
    n=len(labels)
    full=sets(1<<n)
    z=zeros(n)
    choices={full}
    for i,j in combinations(range(n),2):
        if not g[labels[i]]>>labels[j]&1:continue
        allow=(full^(z[i]&z[j]),z[i]|z[j])
        choices={s&t for s in choices for t in allow}
    for j in reversed(range(len(visible),n)):
        choices={(s|(s>>(1<<j)))&sets(1<<j) for s in choices}
    return minimal(choices)
@lru_cache(None)
def remap(mask,order):
    return sum(1<<sum((word>>i&1)<<j for j,i in enumerate(order)) for word in bits(mask))
def every_perm(masks,orders):
    return minimal(remap(mask,order) for order in orders for mask in masks)

small=[values(s) for s in re.findall(r'def link\d+ : Case := ⟨(\[[^\]]*\]),',read('lowerdensity/SmallData.lean'))]
large=[values(s) for t in sorted((src/'lowerdensity').glob('PriceRows*.lean')) for s in re.findall(r'^  ⟨(\[[^]]+\]),',t.read_text(encoding='utf8'),re.M)]
links=small+large
assert Counter(map(len,links))=={8:7,9:61,10:882}
roots=[(values(rows),values(ps)) for rows,ps in re.findall(r'⟨(\[[^]]*\]), (\[[^]]*\]), \[[^]]*\]⟩',read('pathrank/Data.lean'))]
direct=[roots[int(i)] for i in re.findall(r'^  ⟨(\d+), \[',read('master/SmallScreenDirect.lean'),re.M)]
assert [r for r,ps in direct]==small
digest=sha256(json.dumps(links,separators=(',',':')).encode()).hexdigest()
assert digest=='656d578ea44857ad2d6519c0daa402f06c4e83f3496e16968992b99334708fff'
assert len(set(links))==950
if '--native' in sys.argv:
    import subprocess
    cc=[tuple(map(int,row.split())) for row in subprocess.check_output([here/'TenLinks.exe']).splitlines()]
    assert cc==links
    print('TenLinks.exe exact labelled catalogue match')
print('catalogue',digest)

def matrix(g):
    n=len(g)
    assert all(2<=r.bit_count()<=n-4 and r<1<<n and not (r>>j&1) for j,r in enumerate(g))
    assert all((g[i]>>j&1)==(g[j]>>i&1) for i,j in combinations(range(n),2))
    assert not any(g[i]&g[j] for i,j in edges(g))
    for a in powers(n-1):
        assert sum((row&(a if a>>x&1 else ~a)).bit_count() for x,row in enumerate(g))>=4

def endpoints():
    # All light-light positions have codegree ≤3. At link 54, position 0
    # also cannot be a light neighbour.
    side=tuple(f for g in small[:7] for i,row in enumerate(g) if row.bit_count()==4
               for f in projection(g,[i],tuple(bits(row))))
    right=every_perm(side,permutations(range(4)))
    assert small[54][0].bit_count()==4
    exceptional=projection(small[54],[0],tuple(bits(small[54][0])))
    for left in (side,exceptional):
        for f in left:
            adversary=sum(1<<y for y in powers(4) if all(x&y and x|y!=15 for x in bits(f)))
            assert all(h&~adversary for h in right)
    print('codegree-four opposite-light tests:',len(side),len(exceptional),len(right))

# The common neighbours of the pair xy, after removing the centre v,
# are disjoint from both N(v)∩N(x)\{y} and N(v)∩N(y)\{x} by K4-freeness.
@lru_cache(None)
def family(a,b):
    raw=[]
    for g in small[:7]:
        for i,row in enumerate(g):
            for j in bits(row):
                A=tuple(bits(row^(1<<j)))
                B=tuple(bits(g[j]^(1<<i)))
                if (len(A),len(B))==(a,b):raw.extend(projection(g,[i,j],A+B))
    return every_perm(raw,(p+q for p in permutations(range(a)) for q in permutations(range(a,a+b))))
@lru_cache(None)
def options(a,c):
    out=set()
    for b in (1,2):
        for f,h in product(family(a,b),family(c,b)):
            mask=0
            for i,j in product(bits(f),bits(h)):
                left,right=i>>a,j>>c
                allowed=(1 if left|right==sets(b) else 0)|(2 if not left&right else 0)
                label=(i&sets(a))|((j&sets(c))<<a)
                mask|=allowed<<(2*label)
            assert mask
            out.add(mask)
    return minimal(out)
@lru_cache(None)
def possible(a,c,block):
    return any(mask&~block==0 for mask in options(a,c))
PRICES=((),(),(70,77,44),(210,170,142,108),(276,254,232,194,144))
DIRECT=((),(),(0,0,1),(3,3,2,2),(0,0,0,0,3))
def prices(i,m):
    g=links[i]
    d=len(g)
    s=488+1680*(d-8)-104*count(g)
    e=23*(d-8)-12
    for x,row in enumerate(g):
        if bool(m>>x&1)==(d==8):
            p,j=row.bit_count(),(row&m).bit_count()
            sign=1 if d==8 else -1
            s+=sign*PRICES[p][j]
            e+=sign*DIRECT[p][j]
    return s,e
def candidates(i):
    g=links[i]
    d=len(g)
    lower=sum(1<<x for x,row in enumerate(g) if row.bit_count()>(3 if d==8 else 4))
    if i==54:lower|=1
    for m in powers(d):
        if lower&~m:continue
        if d==10 and 104*count(g)+276*(10-m.bit_count())<3776:continue
        s,e=prices(i,m)
        if s<(73 if d==10 else 0):yield m,'slack'
        elif d<10 and e<0 and all(m|p==sets(d) for p in direct[i][1]):yield m,'fee'
def check_paths(i,E,words):
    for p in direct[i][1]:
        assert p.bit_count()==3
        edgeset=sum(1<<k for k,(x,y) in enumerate(E) if p>>x&p>>y&1)
        assert edgeset.bit_count()==2
        assert all(0<w&edgeset<edgeset for w in words)
def names(i):
    g=links[i]
    E,words=forbid(g)
    if i<68:check_paths(i,E,words)
    @lru_cache(3)
    def groups(x,y):
        e=E.index((x,y))
        A=tuple(bits(g[x]^(1<<y)))
        C=tuple(bits(g[y]^(1<<x)))
        positions=[e]+[E.index(tuple(sorted((x,t)))) for t in A]+[E.index(tuple(sorted((y,t)))) for t in C]
        mask=sum(1<<k for k in positions)
        blocks=defaultdict(list)
        for j,w in enumerate(words):
            z=sum((w>>k&1)<<l for l,k in enumerate(positions))
            blocks[w&~mask].append((j,1<<z))
        return len(A),len(C),list(blocks.values())
    @lru_cache(None)
    def peel(x,y,alive):
        a,c,blocks=groups(x,y)
        out=bytearray(alive.to_bytes((len(words)+7)//8,'little'))
        for block in blocks:
            shape=sum(l for j,l in block if out[j//8]>>(j%8)&1)
            if shape and not possible(a,c,shape):
                for j,l in block:out[j//8]&=~(1<<(j%8))
        return int.from_bytes(out,'little')
    return E,words,peel

def generate(i,bad,E,words,peel):
    # Find inclusion-minimal forbidden light sets, then cover all bad masks.
    d=len(links[i])
    forbidden={}
    for n in range(2,d+1):
        for U in combinations(range(d),n):
            sites=sum(1<<j for j in U)
            if not any(not m&sites for m in bad):continue
            if any(z&~sites==0 for z in forbidden):continue
            alive=sets(len(words))
            path=[]
            while alive:
                previous=alive
                for x,y in E:
                    if sites>>x&sites>>y&1:
                        nxt=peel(x,y,alive)
                        if nxt!=alive:
                            path.append((x,y))
                            alive=nxt
                            if not alive:break
                if previous==alive:break
            if not alive:forbidden[sites]=path
    left=set(bad)
    plans=[]
    while left:
        assert forbidden,(i,len(left),min(left))
        key=max(forbidden,key=lambda c:(sum(not c&m for m in left),-len(forbidden[c]),-c.bit_count()))
        assert any(not key&m for m in left),(i,len(left),min(left))
        plans.append(forbidden.pop(key))
        left={m for m in left if m&key}
    return plans

def audit(ten=False,build=False):
    plans_path=here/('intrinsic_ten.json' if ten else 'intrinsic.json')
    data={} if build else json.loads(plans_path.read_text())
    indices=range(68,950) if ten else range(68)
    statistics=Counter()
    types=Counter()
    for i in indices:
        g=links[i]
        matrix(g)
        bad=dict(candidates(i))
        statistics['links']+=1
        for label in bad.values():statistics[f'{len(g)}:{label}']+=1
        if not bad and (ten or not direct[i][1]):continue
        E,words,peel=names(i)
        assert words
        if not bad:continue
        statistics['graphs']+=1
        statistics['blocked words']+=len(words)
        if build:data[str(i)]=generate(i,bad,E,words,peel)
        pending=set(bad)
        for steps in data[str(i)]:
            sites=0
            alive=sets(len(words))
            for x,y in steps:
                assert (x,y) in E
                a,c=g[x].bit_count(),g[y].bit_count()
                assert 2<=a<=4 and 2<=c<=4
                types[tuple(sorted((a,c)))]+=1
                sites|=(1<<x)|(1<<y)
                nxt=peel(x,y,alive)
                assert nxt!=alive
                alive=nxt
            assert not alive
            pending={m for m in pending if m&sites}
            statistics['clauses']+=1
            statistics['steps']+=len(steps)
        assert not pending,(i,sorted(pending))
        peel.cache_clear()
        if ten:possible.cache_clear()
        if ten and (len(E)==20 or statistics['graphs']%25==0):
            print('checked',i-68,'edges',len(E),'words',len(words),'graphs',statistics['graphs'])
    assert len(data)==statistics['graphs']
    if build:plans_path.write_text(json.dumps(data,separators=(',',':'))+'\n',encoding='ascii')
    print('audit',dict(statistics),'pair classes',dict(types))
    print('clauses LF sha256',sha256(plans_path.read_text().encode()).hexdigest())

def arithmetic():
    for d in range(10,23):
        s=488+1680*(d-8)-104*(d*d//4)-276*d
        assert s>=-2084
        assert 23*(d-8)-12>=3*d
    assert max(j+2*(9-j)+(9-j)**2//4 for j in (5,7,9))==17
    assert 2168-104*17-276*9==-2084 and (1524+2084)*14<760*67
    assert 1524*14-760*27==816 and 1524*14-760*28==56
    assert 1524*14<760*29 and 1524*12<760*27
    assert 23*14<12*27
    for d in range(11,23):
        c=488+1680*(d-8)
        if d==11:
            assert max(j+2*(d-j)+(d-j)**2//4 for j in range(5,d+1,2))==26
            assert min(c-104*26-10*276,c-104*22-11*276)==64
        else:
            assert c-104*(d*d//4)-276*d >= (152 if d==12 else 932)
        upper=max(52*(d-4),484)
        assert c-d*upper>=(204 if d==11 else 1400 if d==12 else 2596)
    for i in (1,2):
        for k in range(6-i,12):
            raw=258 if k==4 else 204 if k==5 and i==1 else 104*(k*k//4)+120*(k-i)
            assert raw+1524*(8-k) <= (4776 if i==1 else 6354)
    peak7=[-1]*5
    peak8=[-1]*5
    for i,g in enumerate(links[:7]):
        assert 10<=count(g)<=12
        assert all(any(g[t]&sum(1<<j for j in A) for t in A) for A in combinations(range(8),5))
        for v in range(8):
            rest=sets(8)^(1<<v)
            if sum(g[j].bit_count()>3 for j in bits(rest))<=1:
                assert count(g)-g[v].bit_count()<=9
        for m in powers(8):
            if any(g[j].bit_count()>3 and not m>>j&1 for j in range(8)):continue
            if prices(i,m)[0]<0:continue
            for h in range(5):
                if m.bit_count()<=h:peak8[h]=max(peak8[h],count(g))
                for x in range(8):
                    if (m&~(1<<x)).bit_count()<=h:peak7[h]=max(peak7[h],count(g)-g[x].bit_count())
    print('Max edges on 7 or 8 positions with <=h heavy:',peak7,peak8)
    for h in range(5):
        assert 6*(11-h)+9*h<2*(36+h)
        assert 7+peak7[h]+21<36+h and 8+peak8[h]+16<36+h
        for c in (2,3,4):
            assert h>2 or 104*(8+h+c)>488+276*h+max(PRICES[c])
    assert (1524*14-760*(25-11)+2*4776+6354)//1524==17
    for r in range(2,11):
        floor=min(8*r+2*h-2*(31 if r==10 and h<=1 else r*r//3) for h in range(r+1))
        ceil=(1524*14-760*(24-r)+2*4776+6354)//1524
        assert floor>ceil,(r,floor,ceil)
    print('padding, degree prices, rank budgets, omitted losses, final 12/23 verified')
if __name__=='__main__':
    t=time.perf_counter()
    endpoints()
    arithmetic()
    audit('--ten' in sys.argv,'--generate' in sys.argv)
    print('duration',round(time.perf_counter()-t,2))
