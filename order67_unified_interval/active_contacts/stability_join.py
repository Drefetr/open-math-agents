"""Optional record-level intersection with the 99c1335 family integration."""
import sys
import json
from collections import defaultdict, Counter
from equality import rows, bits, table, family
from stability import BASE, cases


def replay(path, write=False):
    roster = family.read33()
    limits = {(r['H'],r['a']):r for r in rows('joint')}
    floors = {(r['H'],r['a'],r['E']):r['X_min'] for r in rows('stability')}
    old = {(r['H'],r['a'],r['E']):r['X_min'] for r in rows('excess')}
    assert floors.keys() == old.keys() and all(floors[k] >= v for k,v in old.items())
    print('Strictly improved groups',sum(floors[k] > v for k,v in old.items()))
    groups = defaultdict(list)
    tested = 0
    with open(path) as f:
        for line in f:
            tested += 1
            z = json.loads(line)
            H,a,E,e,D = (z[k] for k in ('H','a','E','e','D'))
            v = limits[H,a]
            if H == 34 and E > 50:
                continue
            if E > v['E_max'] or e > v['e_max'] or D > v['D_max']:
                continue
            if D-E > v['Dextra_max'] or e-E > 2*v['extraAA_max']:
                continue
            if a == 27 and E == 14:
                continue  # Link27 plus the omission bound.
            z['X'][0] = max(z['X'][0], v['X_min'], floors[H,a,E])
            z['P'][0] = max(z['P'][0], v['P_min'])
            for b in ('11','12','13'):
                k = b+('_max' if b == '13' else '_min')
                z['pure']['pop'+k] = (min if b == '13' else max)(
                    v['P'+k],z['pure']['pop'+k])
            # Intersect the two small-boundary conditions before the family test.
            # Use the guaranteed number of active neighbours of each exterior vertex
            # only through the boundary theorem. A vertex has at most 13 crossings.
            L = 67-H-a
            options = []
            for u in bits(z['slack_mask']):
                c = D-e-u
                for minimum, cap in cases(L):
                    if c >= minimum and (cap is None or c <= 13*(L+cap)):
                        options.append((u, H if cap is None else cap))
            if not options:
                continue
            m = min(v["mixed_max"], H-z["P"][0], max(c for _,c in options))
            z['slack_mask'] = sum(1 << u for u in set(u for u,c in options))
            z['from33_possible'] = {u:b for u,b in z['from33_possible'].items()
                                    if (z['slack_mask'] >> int(u)) & 1}
            # No lower bound on P follows from a mixed cap alone.
            xs = family.screen(z,roster)
            if not xs:
                continue
            lo,hi = min(x[1] for x in xs),max(x[2] for x in xs)
            groups[H,a,E].append((D,e,z['j'],lo,hi,family.possible(z,hi),m))
    assert tested == 175622
    out = []
    for (H,a,E),g in sorted(groups.items()):
        out.append((H,a,E,len({d for d,*_ in g}),len(g),min(x[3] for x in g),
                    max(x[4] for x in g),max(x[0] for x in g),max(x[6] for x in g)))
    table('stability_join.csv','H a E states records X_min X_max D_max mixed_cap',out,write)
    total = Counter()
    print('H states groups records from33 X_min X_max E_max D_max')
    for H in range(33,44):
        g = [row for row in out if row[0] == H]
        t = {(a,E,z[0]) for (h,a,E),records in groups.items() if h == H for z in records if z[5]}
        counts = [sum(r[3] for r in g),len(g),sum(r[4] for r in g),len(t)]
        total.update(dict(enumerate(counts)))
        print(H,*counts,min(x[5] for x in g),max(x[6] for x in g),
              max(x[2] for x in g),max(x[7] for x in g))
    print('Total',*[total[i] for i in range(4)])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    replay(sys.argv[1])
