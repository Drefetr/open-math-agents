"""Intersect the standalone results with the reduced Agent 2 projection."""
import csv
import io
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
from contacts import BASE, boundary


def input_rows(path, digest=None):
    buf = path.read_bytes().replace(b'\r\n', b'\n')
    if digest:
        assert sha256(buf).hexdigest() == digest
    for row in csv.DictReader(io.StringIO(buf.decode())):
        yield {k:int(v) for k,v in row.items()}


def replay(write=False):
    f = BASE.parent/'inactive_recurrence'
    cover = defaultdict(list)
    for row in input_rows(f/'coverage.csv', '885e8b3ab824f943c717b1f7dd7ee9738c4d4bb9db8576d3dad10eea23f3d2bf'):
        a = row['a']
        cover[a].append((row['t'],row['s'],row['g'],a*row['c']+(67-a)*row['R']))
    states = defaultdict(list)
    for r in input_rows(f/'profiles.csv', '8f875ab8c51008625bcce7f5744d27e181a4e656bc2563d0d94b5608337ff459'):
        if r['reduced']:
            states[r['H'],r['a']].append((r['e'],r['D'],r['slack_mask']))
    floor = defaultdict(dict)
    for row in input_rows(BASE/'excess.csv'):
        if row['X_min'] <= 4*row['H']:
            floor[row['H'],row['a']][row['E']] = row['X_min']
    fields = 'E e D Dextra AA AI c extraAA'.split()
    out = []
    for rec in input_rows(BASE/'profiles.csv'):
        h,a = rec['H'],rec['a']
        limit = [rec[k+'_max'] for k in fields]
        best = [-1]*len(fields)
        x = 4*h+1
        for e,D,mask in states[h,a]:
            if e>limit[1] or D>limit[2]:
                continue
            for u in range(mask.bit_length()):
                if not (mask>>u & 1):
                    continue
                c = D-e-u
                if not boundary(a,h)<=c<=limit[6]:
                    continue
                aa = min(limit[4],(5*a-D)//2)
                if a==24:
                    aa = min(aa,(24-e)//2)
                for t,s,g,y in cover[a]:
                    aa = min(aa,(y-t*e-s*u-g*c)//(2*t))
                if aa<0:
                    continue
                for E,X in floor[h,a].items():
                    i = (e-E)//2
                    if not (0<=i<=limit[7] and E<=limit[0] and D-E<=limit[3]):
                        continue
                    spent = max(E+24*i,6+6*c+20*i)
                    room = 6*a+16*h-11*E-spent
                    if room<0:
                        continue
                    ai = min(limit[5],5*a-D,room//8)
                    x = min(x,X)
                    for j,v in enumerate((E,e,D,D-E,aa,ai,c,i)):
                        if v>best[j]:
                            best[j] = v
        assert min(best)>=0 and x<=4*h
        for key,v in zip(fields,best):
            rec[key+'_max'] = v
        rec['X_min'] = max(rec['X_min'],x)
        out.append(rec)
    assert len(out)==66
    table = []
    for h in range(33,44):
        group = [r for r in out if r['H']==h]
        line = {k:(min if k.endswith('_min') else max)(r[k] for r in group)
                for k in out[0] if k!='a'}
        table.append(line)
    for filename,rows in [('joint.csv',out),('summary.csv',table)]:
        buf = io.StringIO()
        w = csv.DictWriter(buf,fieldnames=list(rows[0]),lineterminator='\n')
        w.writeheader()
        w.writerows(rows)
        if write:
            (BASE/filename).write_text(buf.getvalue())
        else:
            assert (BASE/filename).read_text()==buf.getvalue()
    print('Verified 66 intersections with reduced inactive profiles')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    replay()
