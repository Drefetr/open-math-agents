"""Round three baseline at 35a58112dc. Run with Python 3.10+."""
import csv
import gzip
from collections import Counter
from pathlib import Path
from hashlib import sha256

root = Path(__file__).resolve().parent.parent
if not __debug__:
    raise RuntimeError("Enable assertions")


def read(path):
    file = root / path
    print(sha256(file.read_bytes()).hexdigest(), path)
    with (gzip.open if path.endswith('.gz') else open)(file, 'rt', newline='') as src:
        yield from csv.DictReader(src)


def state(row):
    return tuple(int(row[x]) for x in ('H', 'a', 'E', 'D'))


def counts(rows):
    states = set(map(state, rows))
    return len({k[:3] for k in states}), len(states), len(rows)


# e belongs to the key. aa and u are only one minimizer's values.
caps = {25: 28, 26: 32, 27: 38, 28: 42, 29: 48}
rows = list(read('integration/Latest.csv.gz'))
assert counts(rows) == (399, 6616, 40846)
keep = [v for v in rows if int(v['e']) <= caps.get(int(v['a']), 999)]
assert counts(keep) == (390, 6551, 39502)
states = set(map(state, keep))
print('H,groups,states,records')
for h in range(34, 43):
    print(h, *counts([v for v in keep if int(v['H']) == h]), sep=',')
assert min(int(v['X']) for v in keep) == 77
assert min(int(v['X'])-int(v['E']) for v in keep if v['H']=='42') == 62

parents = {v['id']: v for v in read('simultaneous_selection/transition/Original5.csv')
           if v['outcome'] == 'open'}
seen, successors, tight = set(), set(), Counter()
total = 0
for v in read('integration/Transport.csv.gz'):
    if v['id'] not in parents:
        continue
    assert v['a'] == parents[v['id']]['a']
    seen.add(v['id'])
    successors.add(state(v))
    total += 1
    h, a, E, D = state(v)
    reverse = int(v['reverseH'])
    gaps = [2*(int(v[x])-E)-124-7*(67-a-H)
            for H, x in [(h,'minX'),(reverse,'reverseMinX')]]
    assert min(gaps) >= 0
    if max(gaps) == 0:
        tight[h, reverse, a, E, int(v['support'])] += 1
assert successors <= states and seen == set(parents)
assert (len(seen), len(successors), total) == (119, 187, 135929)
assert tight == {(40,40,27,18,0):85, (37,37,28,16,2):1}
print('Groups, states, records', counts(keep))
print('Parents, successor states, paired rows', len(seen), len(successors), total)
print('Both stored floors tight', tight)
