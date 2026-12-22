"""Optional exact merge with the signed selection replay. No foreign code import."""
import csv
from functools import cache
import gzip
import hashlib
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
SNAPSHOT = HERE/'selected.csv.gz'


def extract(path):
    """Use only m=24, even E<=58 and D<=89, with strict 2E>a."""
    values = {}
    with Path(path).open(newline='') as f:
        for row in csv.DictReader(f):
            m,H,a,E,D,L,x,p,b = (int(row[t]) for t in 'm H a E D loss X pure eleven'.split())
            if m==24 and E<=58 and D<=89:
                key=H,a,E,D
                assert key not in values
                assert (row['status']=='open')==(x<=4*H and p<=H and b<=H)
                values[key]=(L,x,p,b)
    assert set(values)=={(H,a,E,D) for H in range(33,44) for a in range(24,68-H)
                         for E in range(14,59,2) if 2*E>a for D in range(E,90)}
    text = 'H,a,E,D,loss,X,P,eleven\n'
    return (text+''.join(','.join(map(str,k+v))+'\n' for k,v in sorted(values.items()))).encode()


@cache
def read():
    raw = gzip.decompress(SNAPSHOT.read_bytes())
    assert hashlib.sha256(raw).hexdigest()==DIGEST
    rows = csv.reader(raw.decode().splitlines())
    next(rows)
    return {tuple(k): (29*1336-L,x,p,b) for *k,L,x,p,b in (map(int,r) for r in rows)}


@cache
def contacts():
    raw=(HERE/'contacts.csv').read_text()
    assert hashlib.sha256(raw.encode()).hexdigest()=='33378ff9a686eebfc0d4b945724617f54d10c18d0a7ecdf517835cdf216f89fb'
    rows=csv.DictReader(raw.splitlines())
    return {(int(r['H']),int(r['a'])):{k:int(v) for k,v in r.items()} for r in rows}


def compare_contacts(path):
    with Path(path).open(newline='') as f:
        rows=list(csv.DictReader(f))
    assert len(rows)==len(contacts())==66
    for row in rows:
        for k,v in contacts()[int(row['H']),int(row['a'])].items():
            assert int(row[k])==v


DIGEST='80c42938c5241d34417ed717ed4fc4b7e293cdc95448cfe8c5f2e727cc6edb04'
if __name__=='__main__':
    if len(sys.argv)>=3:
        compare_contacts(sys.argv[2])
    if len(sys.argv)>=2:
        assert extract(sys.argv[1])==gzip.decompress(SNAPSHOT.read_bytes())
    print('Selection rows',len(read()))
