"""Reconcile H36 with Round 5 and the earlier endpoint replays."""
import csv
import gzip
import hashlib
from collections import Counter

from Incidence import here, hist, source


def check():
    # Check the actual Round 5 masks, including omitted supports and holes.
    path=source/'integration/round5/update/Reduced.csv.gz'
    assert hashlib.sha256(path.read_bytes()).hexdigest()==(
        'df54c968536dc98592eec3a3e322b7729f6e5c2a2717b941deb5af6da5f6f837')
    old={}
    with gzip.open(path,'rt') as f:
        for r in csv.DictReader(f):
            if int(r['H'])!=36:
                continue
            k=tuple(int(r[i]) for i in ('a','E','D','e','j'))
            assert k not in old
            old[k]=int(r['Xmask'])
    assert len(old)==2270 and sum(v.bit_count() for v in old.values())==12554
    new=hist()
    assert all(old[k]==v>0 for k,v in new.items())
    # Use ordinary edge counts separately from the excess-based search.
    # A witness immediately before the last deletion omits at least j-1.
    floors={27:125,28:125,29:128,30:131,31:136}
    omitted=Counter()
    for k in old.keys()-new.keys():
        a,E,D,e,j=k
        assert E%2==0
        for n,M in floors.items():
            s=a-n
            if s>=j-1:
                assert M+8*s-s*s//3>4*a+E//2
        omitted[a]+=old[k].bit_count()
    assert sum(omitted.values())==3132
    # Match every removed bit to a unique original record, before projecting.
    with (here/'Removed.csv').open() as f:
        for r in csv.DictReader(f):
            assert r['H']=='36' and r['certificate']
            k=tuple(int(r[i]) for i in ('a','E','D','e','j'))
            mask=int(r['removed_mask'])
            assert mask and k in new and mask & old[k]==mask
            old[k]^=mask
    assert not any(old[k] for k in new)
    for name in ('After.csv','Groups.csv'):
        with (here/name).open() as f:
            assert not list(csv.DictReader(f))
    print('Round 5 H36',len(old),'records, 12554 pairs. Outside Round 17 by active count',dict(sorted(omitted.items())))
    print('H36 residues 0. With the replayed H34 and H35 exclusions, reduced H >= 37.')


if __name__=='__main__':
    check()
