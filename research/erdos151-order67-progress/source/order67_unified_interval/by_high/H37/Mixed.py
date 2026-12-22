"""Mixed endpoint after excluding individual witnesses with 131 edges."""
from pathlib import Path
import gzip
import json
from Stars import build, checked
import Add

here = Path(__file__).resolve().parent

def table(cap):
    assert cap in (24,9)
    rows, labels, s, rhs = build(0,1,1,cap,1382,True,(0,5,532),True)
    Add.append([(None,d) for d in rows],1,1382,532)
    if cap==24:
        rhs['lower'] = 20
    for d in rows:
        if cap==24:
            d['lower'] = -d.get('bare',0)
        if 'M' in d:
            key, = [k for k in d if type(k)==tuple and k[0]=='local']
            d[key] -= 8 + 6*(key[-1]>0)
    labels += sorted(set().union(*(set(d) for d in rows))-set(labels),key=str)
    return rows, labels, s, rhs

def points():
    return [(29,29,x,0,5,0,34,24) for x in (99,101)]

def main():
    prices = json.loads(gzip.decompress((here/'Mixed.json.gz').read_bytes()))
    for cap, price in zip((24,9),prices,strict=True):
        line = checked(table(cap),price)
        totals = [sum(a*b for a,b in zip((1,*x),line,strict=True)) for x in points()]
        assert max(totals)<0
        print('Mixed degree five, bare cap',cap,'adjusted upper bounds',totals)

if __name__=='__main__':
    main()
