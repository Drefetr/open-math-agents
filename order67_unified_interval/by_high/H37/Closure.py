"""Reconcile all 23 transfer records with the final integer certificates."""
import csv
import gzip
import hashlib
import json
from pathlib import Path

import Add
import Mixed
import Pure
from Contact import knobs

here = Path(__file__).resolve().parent
SCALE = 10**17


def intake():
    path = here/'Transfer.csv'
    assert hashlib.sha256(path.read_bytes()).hexdigest() == '3df080db433da05484c69905191c495ead628aef96c5ee980f790e6e2165f1d4'
    with path.open() as f:
        data = list(csv.reader(f))[1:]
    masks = {tuple(map(int,row[:6])):int(row[6]) for row in data}
    assert len(masks) == len(data) == 23 and sum(x.bit_count() for x in masks.values()) == 162
    return masks


def supports():
    import sys
    sys.path.insert(0, str(here.parents[2]/'order67_lower'))
    from Order67LowerFloors import propagate
    tables = propagate({(10,37):101, (10,38):110, (10,39):119, (11,47):168,
                        (12,51):178, (12,58):261})
    for r, required in ((10,Add.T10),(11,Add.T11),(12,Add.T12)):
        assert all(tables[r][n] >= v for n,v in required.items())
    assert max(tables[10]) == 49 and max(tables[11]) == 58
    for n in Add.T12:
        for k in range(23,32):
            Add.rounded(n,k)


def upper(system, price, keys):
    cols, labels, s, rhs = system
    assert len(set(labels)) == len(labels) == len(price)
    assert all(type(v) is int for v in price) and min(price[s:]) >= 0
    w = dict(zip(labels,price))

    def dot(f):
        return sum(w[k]*v for k,v in f.items())

    leak = max(0,max(dot(f)-SCALE*f.get('bare',0) for f in cols))
    fixed = 20000*leak-dot(rhs)
    # Transpose the sparse columns and recheck the prices with Python integers.
    sums = [-SCALE*f.get('bare',0) for f in cols]
    index = {key:[] for key in labels}
    for i,f in enumerate(cols):
        for key,value in f.items():
            if value:
                index[key].append((i,value))
    for key,mult in zip(labels,price,strict=True):
        if mult:
            for i,value in index[key]:
                sums[i] += value*mult
    assert max(0,max(sums)) == leak
    result = {}
    for e,D,X in keys:
        cap = fixed-dot(Pure.point(e,D,X))
        # Evaluate the variable terms again in the original Contact order.
        args = (e,D,X,0,0,D-e,e,e-56)
        check = 20000*max(0,max(sums))-sum(q*rhs.get(k,0) for q,k in zip(price,labels))
        check -= sum(w[k]*v for k,v in zip(knobs,args,strict=True))
        assert cap == check
        result[e,D,X] = cap//(2*SCALE)
    return result


def unmixed():
    raw = json.loads(gzip.decompress((here/'Pure.json.gz').read_bytes()))
    covered = set()
    for i,(special,group,chain) in enumerate(raw,1):
        keys = list(map(tuple,group))
        assert keys and len(keys)==len(set(keys)) and type(special) is bool
        for e,D,X in keys:
            assert (e==D==24) == special and 24 <= e <= D <= 27
            assert (e,D,X) not in covered
            covered.add((e,D,X))
        cap = 16
        trace = [cap]
        for U,V,B,price in chain:
            assert keys and B == cap
            assert [U,V] == list(map(max,zip(*(Pure.width(*q) for q in keys))))
            limits = upper(Pure.build(special,U,V,B),price,keys)
            cap = max(limits.values())
            assert cap < B
            trace.append(cap)
            keys = [q for q in keys if limits[q]>=0]
        print(f'Pure{i:02}',len(group),'points, bare caps',trace,flush=True)
        assert not keys
    return covered


def finish(masks):
    assert masks == intake()
    supports()
    Mixed.main()
    prices = unmixed()
    used = set()
    mixed = set()
    for (H,a,E,D,e,j),mask in masks.items():
        assert (H,a,j)==(37,30,1) and 22<=E<=e<=26 and E%2==e%2==0
        if E==22:
            continue
        for X in range(mask.bit_length()):
            if not mask>>X&1:
                continue
            if D-e >= 5:
                assert (E,D,e)==(24,29,24)
                mixed.add(X)
            else:
                assert (e,D,X) in prices
                used.add((e,D,X))
    assert mixed == {99,101} and used == prices and len(used)==38
    for name in ('Floor132','Mixed','Pure','Saturated'):
        after = masks.copy()
        for k in masks:
            H,a,E,D,e,j = k
            stage = ('Floor132' if E==22 else 'Mixed' if D-e>=5 else
                     'Saturated' if D==24 else 'Pure')
            if name == stage:
                after[k] = 0
        masks = after
        yield name, after
    assert not any(masks.values())


if __name__ == '__main__':
    for stage,rest in finish(intake()):
        print(stage,sum(map(bool,rest.values())),sum(v.bit_count() for v in rest.values()))
