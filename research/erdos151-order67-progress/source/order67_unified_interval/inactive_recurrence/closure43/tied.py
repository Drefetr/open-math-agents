"""Project Agent 4's simultaneous prices at the actual mixed count and cut."""
import csv
import json
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/'active_contacts'))
from stability import BASE, Ledger, deletion_table, SCALE

def run():
    data=deletion_table()
    prices=json.loads((BASE/'Stability.json').read_text())
    states={}
    with (HERE/'baseline.csv').open() as f:
        for r in csv.DictReader(f):
            if r['r']=='0' and r['j']=='1':
                a,E,D=(int(r[k]) for k in ('a','E','D'))
                states.setdefault((a,E),set()).add(D)
    for a in (24,25):
        ledger=Ledger(data,a)
        for b,E in sorted(states):
            if b!=a:continue
            for y in prices[str(a)][str(E)]:
                values,h,g,l=ledger.evaluate(E,y)
                for D in sorted(states[a,E]):
                    yield a,E,D,values[D]+h*(67-a),g,l,SCALE

if __name__=='__main__':
    with open(sys.argv[1],'w') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow('a E D rhs cut mixed scale'.split())
        out.writerows(run())
