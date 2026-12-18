"""Join the four Agent 5 tables at fixed H=33, and separate colourable floors."""
import csv
import hashlib
from functools import cache
from pathlib import Path
import sys

from deletion import ceil,terminal
HERE=Path(__file__).resolve().parent
SNAPSHOT=HERE/'fixed33.csv'
SOURCES = {
    'upper/Profiles33.csv':'0d368fc17bbc33cd00f90f796ee987a1570c4f3daf007e5518aa286c34e0101c',
    'SmallProfiles.csv':'5b8f17191a5693a8a597919528a731fa07a01b12bf12a6ad4beb9c087acebc3d',
    'ReinsertionProfiles.csv':'97c467d62dd365e7df93c331ee50151e8cee2391949eb127093b1fac76545a83',
    'upper/Collapse.csv':'9e33b04679b3af7c6cf3d275083dc7cf7feff4013e61e87b70405ba51cc2512b'
}


def rebuild(folder):
    data = []
    for name,digest in SOURCES.items():
        raw = (folder/name).read_bytes().replace(b'\r\n',b'\n')
        assert hashlib.sha256(raw).hexdigest()==digest, name
        data.append(list(csv.reader(raw.decode().splitlines()))[1:])
    upper,small,reinsert,collapse = data
    def key(row):
        return tuple(map(int,row[:3]))
    candidates = {key(v) for v in upper if v[-1]=='open'}
    assert len(candidates)==1388
    fine = {}
    for v in small:
        if v[-1]=='open':
            fine[key(v)] = min(fine.get(key(v),133),int(v[4]))
    all_x = {key(v):int(v[3]) for v in reinsert}
    lines = ['a,e,D,X_min']
    removed = {key(v) for v in collapse if int(v[-1])<0}
    assert len(removed)==812 and len(removed & candidates)==47
    # Triple.py, after Collapse. These are the two complete tested ranges.
    triple = {(a,e,d) for a,e,d in candidates if
              (e==30 and 25<=a<=34 and 0<=d-e<=6) or (e==32 and 28<=a<=34 and 0<=d-e<=2)}
    assert len(triple)==61 and all(e<=28 for a,e,d in candidates-removed-triple)
    for a,e,d in sorted(candidates-removed-triple):
        t=a,e,d
        if a==24 and not 20<=e<=24:
            continue
        x=max(all_x[t],fine.get(t,133) if e<=20 else 0)
        if x<=132:
            lines.append(f'{a},{e},{d},{x}')
    return '\n'.join(lines)+'\n'


@cache
def fixed33():
    raw=SNAPSHOT.read_text()
    assert hashlib.sha256(raw.encode()).hexdigest()==DIGEST
    return {(a,e,d):x for a,e,d,x in (map(int,r) for r in list(csv.reader(raw.splitlines()))[1:])}


def colour(H,overlap=False,repaint=False):
    """Two comparison graphs on all 67 vertices. X and Y use different hosts."""
    W,Q = terminal(0,overlap or repaint)
    result=dict(H=H,scope='original',branch='colourable',W_min=W,Q_min=Q)
    if repaint:
        result['original_X_min']=ceil(1269*(67-H)-492*H,694)
        result['after_fixed_H_reduction_Y_min']=max(0,ceil(231*(67-H)-160*H,91))
    return result


DIGEST='7a2261784116ad2f604b5f4d316efd2a50618193825bdef09bef5cb813bda0fd'
if __name__=='__main__':
    if len(sys.argv)>1:
        assert rebuild(Path(sys.argv[1]))==SNAPSHOT.read_text()
    print('H=33 fixed triples',len(fixed33()),'X >=',min(fixed33().values()))
    for H in range(33,44):
        print(colour(H,repaint=True))
