"""Apply the new necessary conditions to all lifted keys and X values."""
from contextlib import redirect_stdout
import csv
import sys
from pathlib import Path
from functools import cache
import Mixed42
import Pure42
import PureSlack
import Triple42
from Fibre42 import COLUMNS

if not __debug__:
    raise RuntimeError('Enable assertions')
ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT/'integration'/'round3'), str(ROOT/'hall')]
import CrossingHall
import Order67HallStreams as hall


@cache
def crossing():
    v = next(v for v in hall.base if v[0]==25)
    with redirect_stdout(sys.stderr):
        t,s,rhs,beta = hall.run(v,False)
    rows = [(25,t,beta,s,0,rhs,0)] + [r for r in CrossingHall.cuts() if r[0]==25]
    assert len(rows)==10
    return rows


@cache
def concurrent(e,D,B,u):
    c = D-e-u
    return all(t*e+beta*B+s*u+g*c<=rhs
               for a,t,beta,s,g,rhs,zero in crossing() if not zero or not B)


def run(row):
    E,e,D,B,u,f,g,h,lo,hi,tight,mask = row
    assert (D==e+u)==(f+g+h==0)
    if tight:
        assert E==26 and not (f+g+h) and not Pure42.passes(E,e,D,B,u,E+62)
    if not concurrent(e,D,B,u):
        return 0
    if not Triple42.passes(e,D,B,u,f,g,h):
        return 0
    if D==e+u:
        if not PureSlack.passes(e,B,u):
            return 0
        mask &= sum(1<<X for X in range(lo,hi+1) if Pure42.passes(E,e,D,B,u,X))
    return Mixed42.filter_bits(e,D,B,u,f,g,h,mask)


def counts(seq):
    return (len({(r[0],r[2]) for r in seq}),len({r[:3] for r in seq}),len(seq),
            sum(r[-1].bit_count() for r in seq))


def main(source,contacts,out):
    Mixed42.load(contacts)
    with open(source) as stream:
        reader=csv.reader(stream)
        assert next(reader)==COLUMNS
        old=[tuple(map(int,r)) for r in reader]
    assert counts(old)==(220,727,129433,2332391)
    assert sum(r[-2] for r in old)==7
    new=[]
    for r in old:
        m=run(r)
        if m:
            assert not (m & ~r[-1])
            new.append((*r[:8],(m&-m).bit_length()-1,m.bit_length()-1,0,m))
    assert max(r[1] for r in new)<=22
    with open(out,'w',newline='') as stream:
        w=csv.writer(stream,lineterminator='\n')
        w.writerow(COLUMNS)
        w.writerows(new)
    print('E,old_states,old_records,old_hist,old_pairs,states,records,hist,pairs,min_X,min_X_minus_E,max_e')
    for E in [*range(16,29,2),0]:
        a=[r for r in old if not E or r[0]==E]
        b=[r for r in new if not E or r[0]==E]
        print(E or 'all',*counts(a),*counts(b),min((r[8] for r in b),default=''),
              min((r[8]-r[0] for r in b),default=''),max((r[1] for r in b),default=''),sep=',')


if __name__=='__main__':
    main(*sys.argv[1:])
