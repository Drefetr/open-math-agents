"""Independent check of the 96ac27e reconciliation, before round-five intakes.

Expand bit X into integer sets. Reconstruct the small-support masks from
finer rows, then compare all records and every legacy summary field.
"""
import csv
import gzip
import sys
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
I = Path(__file__).resolve().parents[1]
R = I/'round4'


def rows(path):
    with (gzip.open if path.suffix == '.gz' else open)(path, 'rt', newline='') as f:
        yield from csv.DictReader(f)


def key(r, columns='H a E D e j'):
    return tuple(int(r[name]) for name in columns.split())


@lru_cache(maxsize=8192)
def bits(raw):
    n = int(raw, 0)
    assert n >= 0
    return frozenset(i for i, bit in enumerate(bin(n)[:1:-1]) if bit == '1')


def sizes(keys):
    return len({k[:4] for k in keys}), len({k[:3] for k in keys}), len(keys)


def check_bounds(path, records):
    remaining = set(records)
    for r in rows(path):
        k = key(r)
        remaining.remove(k)
        xs = records[k]
        near = sum(2**(x-67) for x in xs if 67 <= x <= 80)
        assert key(r, 'Xmin Xmax near') == (min(xs), max(xs), near), k
    assert not remaining


def endpoint(old):
    fields = 'E e D aa u m5 m6 m7'
    cuts = {}
    for r in rows(I.parent/'hall/edge109/Cuts.csv'):
        h = key(r, fields)
        x, y = bits(r['input_Xmask']), bits(r['retained_Xmask'])
        assert h[:2] == (18,18) and h not in cuts and y <= x
        cuts[h] = x, y
    assert len(cuts) == 2782
    before, after = set(), set()
    seen = set()
    for r in rows(R/'Masks42.csv.gz'):
        h = key(r, fields)
        assert h not in seen
        seen.add(h)
        E, e, D = h[:3]
        xs = bits(r['retained_Xmask'])
        if xs:
            old[42,25,E,D,e,1].update(xs)
        if (E,e) == (18,18):
            x, y = cuts.pop(h)
            assert xs <= x == bits(r['input_Xmask'])
            before.update((h,t) for t in xs)
            after.update((h,t) for t in xs if t in y)
    assert not cuts and len(seen) == 16518
    for pairs, expected in [(before,(1451,34023,37,1223)), (after,(1160,27052,37,1206))]:
        assert (len({h for h,t in pairs}), len(pairs), len({h[2] for h,t in pairs}),
                len({(h[2],t) for h,t in pairs})) == expected
    assert {(h,t) for h,t in after if h[3] >= 5} == {
        ((18,18,18,5,0,0,0,0),t) for t in range(85,138)}
    layer = defaultdict(set)
    for h,t in after:
        layer[42,25,18,h[2],18,1].add(t)
    assert sum(xs != old[k] for k,xs in layer.items()) == 8
    return layer


def baseline(out):
    old = defaultdict(set)
    for r in rows(R/'Support25.csv.gz'):
        H,E,D,e = key(r, 'H E D e')
        old[H,25,E,D,e,1].update(bits(r['retained']))
    remaining = set(old)
    for r in rows(R/'Records25.csv'):
        k = key(r)
        remaining.remove(k)
        assert old[k] == bits(r['retained'])
    assert not remaining
    old = defaultdict(set, {k:v for k,v in old.items() if v})
    layer = endpoint(old)
    for r in rows(out/'Wide.csv.gz'):
        k = key(r)
        assert k[1] >= 26 and k not in old
        old[k] = bits(r['Xmask'])
    old = dict(old)
    check_bounds(R/'Reduced.csv.gz', old)
    assert sizes(old) == (5939,365,35415)
    assert sum(map(len,old.values())) == 439285
    floor = {k for k in old if k[1:3] == (25,16)}
    high = {k for k in old if k[0] == 42 and k[4] == 20}
    assert sizes(floor) == (227,9,674) and len(high) == 78 and len(floor & high) == 26
    assert [sum(len(old[k]) for k in block) for block in (floor,high,floor & high)] == [
        14795,2394,798]
    live = old.keys() - floor - high
    assert sizes(live) == (5686,355,34689)
    assert {k for k in live if k[0] == 42} == layer.keys()
    new = {k:layer.get(k,old[k]) for k in live}
    assert sum(map(len,new.values())) == 422877
    holes = [1+max(xs)-min(xs)-len(xs) for xs in new.values()]
    assert sum(bool(n) for n in holes) == 1672 and sum(holes) == 1708
    return old, new


def assignments(old, new):
    for catalogue, expected in [(old,(253,29,772)), (new,(241,28,739))]:
        assert sizes({k for k in catalogue if k[0] == 34}) == expected
    assert Counter(k[2] for k in old if k[:2] == (41,25)) == {16:104,18:63,20:28}
    assert Counter((k[2],k[4]) for k in new if k[:2] == (41,25)) == {
        (18,18):33,(18,20):30,(20,20):28}
    order26 = {k for k in new if k[1] == 26}
    assert len(order26) == 6480
    assert sizes({k for k in order26 if k[2] < 26}) == (868,38,4882)
    tight = {k for k,v in new.items() if 77 in v}
    assert min(map(min,new.values())) == 77 and sizes(tight) == (35,15,92)
    assert all(k[0]+k[1] == 67 for k in tight)
    assert Counter(k[0] for k in tight) == {34:17,35:21,36:21,37:11,38:22}
    # Check sign marginals only. Signed.py independently joins common assignments.
    ids, zero = [], []
    for r in rows(I/'round3/v3/Paired3.csv.gz'):
        for columns, name in [('H a E D e','Xmask'), ('reverseH a E reverseD e','reverseXmask')]:
            k = key(r, columns) + (1,)
            assert bits(r[name]) <= new[k]
        ids.append(r['id'])
        if int(r['c']) == 0:
            zero.append(r['id'])
    assert (len(ids),len(zero),len(set(ids))) == (53860,42741,92) and set(zero) == set(ids)


def main(out):
    old, new = baseline(out)
    assignments(old,new)
    remaining = set(old)
    for r in rows(out/'Records.csv.gz'):
        k = key(r)
        remaining.remove(k)
        assert bits(r['input_Xmask']) == old[k]
        assert bits(r['retained_Xmask']) == new.get(k,set())
    assert not remaining
    check_bounds(out/'Reduced.csv.gz', new)
    print('Independent X sets', sizes(old), sum(map(len,old.values())),
          'to', sizes(new), sum(map(len,new.values())))


if __name__ == '__main__':
    main(Path(sys.argv[1]))
