"""Apply this package to Agent 6's 706 family groups at 42c2aac.

Run after bash replay.sh.  Python 3.10+, standard library only.  This is
an optional intersection, deliberately separate from the contact proof.
The other inputs are ../integration/FamilyJoin.md (3b657f1) and the
H=34, E=52 exclusion in ../pure_neighbourhoods/Conflict.md (6930276).
Their proofs and computational dependencies are imported separately.

No changes to the frozen integration projection are needed. Its contacts
snapshot used an earlier pricing run. We check dominance of every numeric
entry by direction of the inequality, not byte equality of two versions.
"""
from collections import defaultdict
from joint import input_rows, BASE

INTEGRATION = BASE.parent/'integration'
OLD = '33378ff9a686eebfc0d4b945724617f54d10c18d0a7ecdf517835cdf216f89fb'
FAMILIES = 'a5a2c813f02a9591e7a1bad53d44b25b51b6f23f055fb6e71788c43c26d4c8ff'


def profile(rows):
    data = {(r['H'],r['a']):r for r in rows}
    assert len(data)==66
    return data


def replay():
    old = profile(input_rows(INTEGRATION/'contacts.csv', OLD))
    new = profile(input_rows(BASE/'profiles.csv'))
    merged = profile(input_rows(BASE/'joint.csv'))
    changed = 0
    for pair, snapshot in old.items():
        for k,v in snapshot.items():
            if k in ('H','a'):
                continue
            assert k.endswith(('_min','_max'))
            sign = 1 if k.endswith('_min') else -1
            a,b,c = sign*v,sign*new[pair][k],sign*merged[pair][k]
            assert a <= b <= c
            changed += a < b
    print('Strictly improved entries in the frozen contacts subset',changed)
    fixed = {(r['H'],r['a'],r['E']):r['X_min'] for r in input_rows(BASE/'excess.csv')}
    by_h = defaultdict(list)
    old_groups = list(input_rows(INTEGRATION/'families.csv',FAMILIES))
    assert len(old_groups)==706
    contact_removed = []
    conflict_removed = []
    for g in old_groups:
        h,a,e = key = g['H'],g['a'],g['E']
        row = merged[h,a]
        lower = max(g['X_min'],fixed[key],row['X_min'])
        if e>row['E_max'] or lower>g['X_max']:
            contact_removed.append((key,g['records']))
        elif h==34 and e==52:
            conflict_removed.append((key,g['records']))
        else:
            by_h[h].append((a,e,lower,g['X_max'],row['P_min'],row['P11_min']))
    assert len(contact_removed)==13 and conflict_removed==[((34,33,52),3)]
    print('Contact exclusions (H,a,E), records',contact_removed)
    print('Separate conflict exclusion',conflict_removed)
    print('H groups X_min X_max E_max P_min P11_min')
    for h in range(33,44):
        rows = by_h[h]
        assert rows
        a,e,lo,hi,p,b = zip(*rows)
        print(h,len(rows),min(lo),max(hi),max(e),min(p),min(b))
    assert sum(map(len,by_h.values()))==692
    print('Possible (H,a,E) at X=67',
          [(h,a,e) for h,rows in by_h.items() for a,e,l,u,p,b in rows if l<=67<=u])


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    replay()
