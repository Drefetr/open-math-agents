"""Apply only the new a=25 ceiling on top of the pinned Hall replay."""
import csv
import gzip
import sys
from hashlib import sha256
from pathlib import Path

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
if not __debug__:
    raise RuntimeError('Enable assertions')


def load(path,digest):
    src=ROOT/path
    assert sha256(src.read_bytes()).hexdigest()==digest
    with (gzip.open if path.endswith('.gz') else open)(src,'rt',newline='') as f:
        yield from csv.DictReader(f)


def counts(rows):
    return [len({r[:k] for r in rows}) for k in (3,4,6)]


def main(dest):
    caps={25:28,26:32,27:38,28:42,29:48}
    old=[tuple(int(r[s]) for s in 'H a E D e j'.split()) for r in load(
        'integration/Latest.csv.gz','4cd90c7e1153acdc5fa9fce08516b30556be0a273d5fd4b0623440faa5db5485')
        if int(r['e'])<=caps.get(int(r['a']),999)]
    new=[r for r in old if r[1]!=25 or r[4]<=24]
    assert counts(old)==[390,6551,39502] and counts(new)==[379,6404,38273]
    assert len(new)==len(set(new))
    print('Before/after groups, states, records',counts(old),counts(new))
    print('H=42',counts([r for r in old if r[0]==42]),counts([r for r in new if r[0]==42]))
    with open(dest,'w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(['H','a','E','D','e','j','keep'])
        out.writerows((*r,int(r[4]<=24)) for r in old if r[1]==25)
    ids={v['id'] for v in load('simultaneous_selection/transition/Original5.csv',
        '6406314b87c310a11c166465b07c4e3f1d99007c85368fce66dcf5bd2870faa8') if v['outcome']=='open'}
    seen=set()
    target={}
    total=0
    states=set()
    for r in load('integration/Transport.csv.gz',
                  'ad28ff37c073d46c8cb2156dde31cb05cce2baed08a56b5c5e354bb1fc7ed894'):
        if r['id'] not in ids:
            continue
        seen.add(r['id'])
        total+=1
        h,a,E,D,e,g,x,y=(int(r[k]) for k in 'H a E D e reverseH minX reverseMinX'.split())
        assert a>25
        states.add((h,a,E,D))
        if all(2*(z-E)==124+7*(67-H-a) for H,z in ((h,x),(g,y))):
            key=h,g,a,E,e
            target[key]=target.get(key,0)+1
    assert seen==ids and (len(ids),len(states),total)==(119,187,135929)
    assert target=={(40,40,27,18,18):85,(37,37,28,16,16):1}
    print('Unchanged both-tight counts',target)


if __name__=='__main__':
    main(sys.argv[1] if len(sys.argv)>1 else HERE/'Frontier.csv')
