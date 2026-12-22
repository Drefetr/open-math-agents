"""Replay the signed objective bounds using integer prices. No LP solver."""
from collections import defaultdict
import csv
import hashlib
import io
import json
import subprocess
import tempfile
from pathlib import Path

from deletion_rows import delete_count, exact
from contacts import system, boundary, states, BASE

LABELS = ("X P P11 P12 -P13 -E -e -D -AA -AI -c -extraAA -k8 -k9 -k10 "
          "-k10up -b8 -b9 -b10 rich loss gross -mixed W -W k8 k10up -Dextra").split()
SCALE = 10**18
DIGEST = 'a4b6a0075018ce5fc28d71e851b4bd71354789b411a879122c695224b00fcbe8'


def load_data(buf):
    buf = buf.replace(b'\r\n', b'\n')
    assert hashlib.sha256(buf).hexdigest() == DIGEST
    header, *rows = csv.reader(io.StringIO(buf.decode()))
    assert header == ['t', 'E', 'D', 'loss']
    return [tuple(map(int, r)) for r in rows]


def deletion_table():
    source = BASE.parents[1]/'order67_lower33'/'UpperFloor.cpp'
    with tempfile.TemporaryDirectory() as temp:
        exe = Path(temp)/'table'
        subprocess.run(['g++', '-O3', '-std=c++17', source, '-o', exe], check=True)
        return load_data(subprocess.check_output([exe]))


def sense(label):
    return -1 if label.startswith('-') else 1


def name(label):
    return label.lstrip('-') + ('_max' if sense(label) < 0 else '_min')


class Check:
    def __init__(self, data, a):
        self.a = a
        self.highs = range(33, 68-a)
        self.eq, self.rhs, columns = system(a, states(data, a))
        self.tags = [tag for tag,_,_ in columns]
        self.excesses = sorted({v[1] for v in self.tags if v[0]=='s'})
        self.rows = defaultdict(list)
        self.obj = [obj for tag, r, obj in columns]
        groups = defaultdict(list)
        for index, (tag, row, obj) in enumerate(columns):
            groups[tag[0] if tag[0] in ('s','g','v') else 'aux'].append(index)
            for k, v in row.items():
                assert type(v) is int
                if v:
                    self.rows[k].append((index, v))
        self.limit = []
        # 67 vertices, 67 peeling choices, one deletion state.
        # At most 1742 triangles and two copies of <= 67*13*24 paths.
        for key, count in [('v', 67), ('g', 67), ('s', 1), ('aux', 50000)]:
            ids = groups[key]
            assert ids and ids == list(range(ids[0], ids[-1]+1))
            self.limit.append((slice(ids[0], ids[-1]+1), count))

    def fixed(self, E):
        assert E in self.excesses
        self.chosen = [idx for idx,t in enumerate(self.tags) if t[:2]==('s',E)]
        for j in range(1,self.a-23):
            key = 'del'+str(j)
            if j < delete_count(self.a,E):
                self.rows.pop(key, None)
            elif key not in self.rows:
                self.rows[key] = [(i,exact(self.a,j,int(t[3]>0),t[1]+t[2],t[4],t[5]))
                                  for i,t in enumerate(self.tags) if t[0]=='v']

    def small_cut(self, price, branch, H):
        # One case at a time. Discard the extra row immediately afterwards.
        assert self.a+H < 67 and self.a in (25,26,27)
        name = ('many','fewX','fewY')[branch]
        assert name not in self.rows
        self.rows[name] = self.rows['boundary'].copy()
        self.rhs[name] = 9 if not branch else 4
        if branch:
            self.rows[name].append((self.tags.index((name[-1],)), -1))
        value = self.witness('X',price,True)[H-33]
        del self.rows[name], self.rhs[name]
        return value

    def witness(self, label, price, fixed=False):
        goal = label.lstrip('-')
        assert label in LABELS and goal in self.obj[0]
        err = [-SCALE*sense(label)*o.get(goal, 0) for o in self.obj]
        for k, y in price.items():
            assert type(y) is int and (y >= 0 or k in self.eq) and k in self.rows, k
            for j, v in self.rows[k]:
                err[j] += v*y
        cost = 0
        for part,cap in self.limit:
            if fixed and cap==1:
                cost += max(err[j] for j in self.chosen)
            else:
                cost += cap*max(0, max(err[part]))
        base = sum(price.get(k,0)*v for k,v in self.rhs.items()) - cost
        step = 2 if goal in ('W','E','e','AA','extraAA','gross') else 1
        units = 2 if goal in ('AA','extraAA') else 1
        def bound(H):
            n = base + price.get('high',0)*H + price.get('boundary',0)*boundary(self.a,H)
            return (-((-n)//(step*SCALE)))*(step//units)
        return [bound(H) for H in self.highs]


def replay(data, prices, fixed, write=False):
    cuts = json.loads((BASE/'Cuts.json').read_text())
    detail = []
    rows = []
    total = 0
    for a in range(24,35):
        C = Check(data, a)
        cert = prices[str(a)]
        assert set(cert) == set(LABELS)
        answers = {}
        for label, vectors in cert.items():
            assert vectors
            total += len(vectors)
            answers[label] = [max(g) for g in zip(*(C.witness(label,y) for y in vectors))]
        for j,H in enumerate(C.highs):
            rows.append([H,a]+[sense(k)*answers[k][j] for k in LABELS])
        for e in C.excesses:
            C.fixed(e)
            vectors = fixed[str(a)][str(e)]
            total += len(vectors)
            assert vectors
            answers = [max(g) for g in zip(*(C.witness('X',y,True) for y in vectors))]
            for h,x in zip(C.highs,answers):
                if e == 14 and 25<=a<=27 and h+a<67:
                    split = cuts[str(a)][str(h)]
                    assert len(split) == 3
                    total += len(split)
                    x = max(x, min(C.small_cut(y,b,h) for b,y in enumerate(split)))
                detail.append([h,a,e,delete_count(a,e),min(4*h+1,x)])
        print('checked a =', a, 'over', len(C.obj), 'columns', flush=True)
    rows.sort()
    assert len(rows) == 66
    hdr = [name(k) for k in LABELS]
    summary = []
    for H in range(33,44):
        values = list(zip(*(line[2:] for line in rows if line[0]==H)))
        summary.append([H]+[(min if sense(k)>0 else max)(v) for k,v in zip(LABELS,values)])
    detail.sort()
    header = ['H','a','E','hitting_size','X_min']
    ext = []
    for h,a,*row in rows:
        keep = [(e,x) for H,A,e,j,x in detail if (H,A)==(h,a)
                and x<=4*h and e<=row[hdr.index('E_max')]]
        assert keep
        ext.append([h,a,max(row[0],min(x for e,x in keep)),max(e for e,x in keep)])
    for row in summary:
        items = [v for v in ext if v[0]==row[0]]
        row[1] = min(r[2] for r in items)
        row[1+hdr.index('E_max')] = max(r[3] for r in items)
    for row,(_,_,x,e) in zip(rows,ext):
        row[2] = x
        row[2+hdr.index('E_max')] = e
    for file, table in [('excess.csv', [header]+detail),
                        ('profiles.csv', [['H','a']+hdr]+rows),
                        ('bounds.csv', [['H']+hdr]+summary)]:
        out = io.StringIO()
        csv.writer(out, lineterminator='\n').writerows(table)
        if write:
            (BASE/file).write_text(out.getvalue())
        else:
            assert out.getvalue() == (BASE/file).read_text(), file
    print(total, 'price vectors verified for', len(rows)*len(LABELS)+len(detail), 'bounds')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    replay(deletion_table(), json.loads((BASE/'Prices.json').read_text()),
           json.loads((BASE/'Fixed.json').read_text()))
