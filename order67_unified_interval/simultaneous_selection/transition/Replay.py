"""Replay all six certificates and classify the 514 original triples."""
import csv
import io
import sys
from pathlib import Path
from collections import Counter

HERE=Path(__file__).resolve().parent


def table():
    with (HERE.parent/'Open33.csv').open(newline='') as stream:
        rows = [(int(r['a']),int(r['e']),int(r['D'])) for r in csv.DictReader(stream)]
    with (HERE/'Incidence25.csv').open(newline='') as stream:
        debt = {(int(r['a']),int(r['e']),int(r['D'])) for r in csv.DictReader(stream)
                if r['outcome']=='excluded'}
    out=io.StringIO()
    w=csv.writer(out,lineterminator='\n')
    w.writerow(['a','e','D','exclusion'])
    freq=Counter()
    for a,e,d in rows:
        name = 'open'
        if a==24:
            name='Order24'
        elif (a,e,d) in debt:
            name='Incidence25'
        elif a==25:
            if e>=20:
                name='Order25'
            elif e==18:
                assert d<=25
                name='Early25'
            elif e==16:
                assert d<=25
                name='Sixteen' if d<=23 else 'Last25'
            else:
                assert e==14 and 14<=d<=26
        w.writerow([a,e,d,name])
        freq[name]+=1
    print(freq)
    assert len(set(rows))==len(rows)==514
    assert freq==dict(open=399,Order24=26,Incidence25=45,Order25=26,
                      Early25=8,Sixteen=8,Last25=2)
    path=HERE/'Selection.csv'
    if '--write' in sys.argv:
        path.write_text(out.getvalue())
    assert path.read_text()==out.getvalue()


if __name__=='__main__':
    import Order24, Order25, Incidence25, Early25, Sixteen, Last25
    for module in (Order24,Order25,Incidence25,Early25,Sixteen,Last25):
        module.replay()
    table()
