"""Transfer to the original 34-high host. These masks are indexed by D0."""
from Integrate import *
from tempfile import TemporaryDirectory
from subprocess import run, check_output

THREE=ROOT/'hall/edge110/round4/three_bare'
def verify_seven(out):
    source=(THREE/'Seven.cpp').read_text()
    assert source.count('budget=8*order+26;')==1
    with TemporaryDirectory() as temp:
        f=Path(temp)/'Seven28.cpp'
        f.write_text(source.replace('budget=8*order+26;', 'budget=8*order+28;'))
        exe=Path(temp)/'seven'
        run(['g++','-std=c++17','-O3','-I',THREE,f,'-o',exe],check=True)
        result=check_output([exe])
    prefix=(THREE/'Seven.txt').read_bytes().split(b', prefixes')[0]
    assert result==prefix+b', prefixes 4315 13381 5644 185 0 0 0\n'
    (out/'Seven28.txt').write_bytes(result)
    weights=check_output([sys.executable,'-B',THREE/'Profiles.py'])
    assert weights==(THREE/'Profiles.txt').read_bytes()
    assert all(line.split()[4]==b'99' for line in weights.splitlines())
    assert 125-22-2*3==97<99

def verify(out):
    live=index(out/'Reduced.csv.gz',KEY,'Xmask')
    assert min(k[0] for k in live)==35 and set(k[1] for k in live)==set(range(25,33))
    assert all(e==E==18 for H,a,E,D,e,j in live if a==25)
    for b in (0,1,2):
        assert 125-22-2*b < 104-2*b
        assert 125-20-2*b-(104-2*b)==1
    # At B=3 the exterior weight bound 99 rules out e=22.
    # At e=20 the prescribed comparison eliminates B=3 even at equality.
    assert 1320*30>39540
    budget=39540-1320*28-150*15
    assert budget==330 and budget<900 and budget//39==8
    viable=set()
    for e in (20,22):
        for b in range(63):
            Z=e+2*b
            if b<=2 or Z>=30:continue
            if b==3:
                assert 125-Z<=99
                continue
            assert (e,b)==(20,4)
            for c in range(2,126):
                for u in range(126-c):
                    if 1320*Z+150*15+900*u+39*c<=39540:
                        viable.add((e,b,c,u))
    assert viable=={(20,4,c,0) for c in range(2,9)}
    counts=Counter()
    records=[]
    for row in rows(out/'Original34.csv'):
        H,a,e=row[:3]
        x=row.retainedD0
        y=0
        reason='keep'
        if a==33:
            reason='support'
        elif a==25 and e>22:
            reason='embedded'
        elif a==25 and e==22:
            reason='seven28'
        elif a==25 and e==20:
            reason='four'
            y=x&sum(1<<(e+c+u) for _,b,c,u in viable)
        else:
            y=x
        assert not y&~x
        counts[reason]+=(x^y).bit_count()
        records.append((H,a,e,x,y,reason if x!=y else 'keep'))
    assert counts==Counter(support=196,embedded=75,seven28=25,four=18)
    alive=[(a,e,d) for h,a,e,x,y,r in records for d in bits(y)]
    assert len(alive)==1246 and min(alive)==(25,18,18)
    print('Original 34 losses after A1+A4',counts,'remaining',len(alive),
          'maxima',tuple(map(max,zip(*alive))))
    write(out,'Predecessors.csv','H0 a e0 inputD0 retainedD0 certificate',records)

if __name__=='__main__':
    out=Path(sys.argv[1])
    verify(out)
    verify_seven(out)
