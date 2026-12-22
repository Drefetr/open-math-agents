"""Outer projection and deletion inputs of End76.md. Use the round-one output of Harvest.py."""
import csv
import sys
from deletion import terminal
from model import penalty

def check(source):
    with open(source) as f:
        rows=[{k:int(v) for k,v in row.items()} for row in csv.DictReader(f)
              if row['H']=='43']
    assert len(rows)==195
    assert all(r['E'] in (20,22,24) and 2*r['x']>=132+r['E'] for r in rows)
    use=[r for r in rows if 2*r['x']==132+r['E']]
    assert [sum(r['E']==E for r in use) for E in (20,22,24)]==[21,14,7]
    assert all(r['a']==24 and r['e']%2==0 and r['E']<=r['e']<=r['D']<=r['E']+8
               and r['Q']>=(38198 if r['D']<=23 else 38154) for r in use)
    assert terminal(1,True)[1]==37224
    assert all(penalty(w)==0 for w in range(19))
    assert all(penalty(2*b)-penalty(2*b-2)<=10+4*(b>=12) for b in range(6,14))
    print('H=43, 2X=132+E: 42 input records checked, terminal floor 37224')

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    check(sys.argv[1])
