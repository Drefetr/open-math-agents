"""Independent set check at the published record granularity, before finer joins."""
import csv
import gzip
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Assertions required")

ROOT = Path(__file__).resolve().parents[3]
BASE = ROOT / 'integration/round5/Records.csv.gz'
A1 = ROOT / 'simultaneous_selection/round5'
A2 = ROOT / 'inactive_recurrence/round5'
A3 = ROOT / 'hall/edge110/round5/one_inactive'
A4 = ROOT / 'critical_transfer/round5'
A5 = ROOT / 'active_contacts/round5'


def table(path):
    seen = set()
    with (gzip.open if path.suffix == '.gz' else open)(path, 'rt') as f:
        for row in csv.DictReader(f):
            k = tuple(int(row[n]) for n in ('H', 'a', 'E', 'D', 'e', 'j'))
            assert k not in seen, (path, k)
            seen.add(k)
            yield k, row


def values(text):
    v = int(text)
    assert v >= 0
    return frozenset(i for i, b in enumerate(reversed(bin(v)[2:])) if b == '1')


def loss(path, universe):
    out = {}
    for k, row in table(path):
        old = universe[k]
        if path.parent == A4:
            H, a, E, D, e, j = k
            assert a == 26
            assert (min(old), max(old)) == (int(row['Xmin']), int(row['Xmax']))
            assert {x-67 for x in old if 67 <= x <= 80} == values(row['near'])
            keep = E >= 20 and j == 1
            assert int(row['keep']) == keep
            new = old if keep else frozenset()
        else:
            assert values(row['input_Xmask']) == old
            new = values(row['retained_Xmask'])
        assert new <= old and (new == old or row['certificate'].strip())
        out[k] = old - new
    if path.parent == A4:
        assert out.keys() == {k for k in universe if k[1] == 26}
    if path.parent == A2:
        assert out.keys() == {k for k in universe if k[0] in (34, 35)}
    return out


def totals(d):
    keys = {k for k in d if d[k]}
    return (len({k[:4] for k in keys}), len({k[:3] for k in keys}),
            len(keys), sum(map(len, d.values())))


def drop(d, delta):
    return {k: v - delta[k] if k in delta else v for k, v in d.items()}


def cross():
    base = {k: values(row['retained_Xmask']) for k, row in table(BASE)
            if int(row['retained_Xmask'])}
    assert totals(base) == (5686, 355, 34689, 422877)
    sources = [('1', A1/'GreedyCuts.csv'), ('2', A2/'Records.csv'),
               ('3', A3/'Intake.csv'), ('4', A4/'Records.csv'),
               ('5', A5/'Intake.csv'), ('1+4', A1/'Greedy26.csv')]
    # Each row gives standalone and cumulative residuals and the overlap
    # of standalone losses with all previous losses (records, pairs).
    checks = {
        '1': ((4643,310,24848,292595), (4643,310,24848,292595), (0,0)),
        '2': ((5187,302,32974,414305), (4337,273,23931,288362), (798,4339)),
        '3': ((5525,341,34281,415993), (4185,262,23558,281666), (35,188)),
        '4': ((5260,339,30943,356236), (4010,256,21788,250111), (1976,35086)),
        '5': ((5555,344,32382,389366), (3911,248,20567,234831), (1095,18231)),
        '1+4': ((5480,347,31980,380893), (3907,248,19738,224988), (1880,32141)),
    }
    current = base
    lost = {}
    print('Agent, standalone residual, cumulative residual, common record and X losses, complementary record losses')
    for label, path in sources:
        delta = loss(path, base)
        lost[label] = delta
        alone = drop(base, delta)
        overlap = sum(len(delta[k] - current[k]) for k in delta)
        overlap_keys = sum(not current[k] and not alone[k] for k in delta)
        complementary = {k for k in delta if current[k] and alone[k] and current[k] <= delta[k]}
        # Two partial cuts can eliminate a record that each keeps alone.
        if label == '5':
            assert complementary == {(35,32,46,D,e,j) for D,e in [(48,46),(48,48),(51,46)]
                                     for j in (2,3,4)}
            k = min(complementary)
            assert base[k] == {81,82,83,84}
            assert base[k] - lost['2'][k] == current[k] == {81,82}
            assert alone[k] == {83,84}
        else:
            assert not complementary
        before = totals(current)
        current = drop(current, delta)
        now = totals(current)
        assert before[3]-now[3]+overlap == sum(map(len, delta.values()))
        assert before[2]-now[2]+overlap_keys-len(complementary) == sum(len(v)==len(base[k]) for k,v in delta.items())
        check = totals(alone), now, (overlap_keys, overlap)
        assert check == checks[label], (label, check)
        print(label, *check, len(complementary))
    # Test the combined loss for all reasons without the prefix order.
    assert lost['1'].keys().isdisjoint(lost['1+4'])
    assert all(current[k] == base[k].difference(*(d.get(k, ()) for d in lost.values()))
               for k in base)
    assert all(current[k] == base[k] for k in base if k[0] == 42)
    assert totals({k:v for k,v in current.items() if k[0]==35}) == (196,27,631,3430)
    assert {k for k,v in current.items() if v and min(v) <= 80} == {(37,27,30,43,30,2)}
    assert current[37,27,30,43,30,2] == set(range(80,95))
    gaps = [max(v) - min(v) + 1 - len(v) for v in current.values() if v]
    assert (sum(g > 0 for g in gaps), sum(gaps)) == (772,781)
    return current


def compare(path):
    current = cross()
    checked = {k:values(row['coarse_Xmask']) for k,row in table(path)}
    assert current.keys() == checked.keys()
    for k in current:
        assert current[k] == checked[k], (k, current[k], checked[k])
    print('Matched coarse masks for', len(checked), 'keys')


if __name__ == '__main__':
    compare(Path(sys.argv[1]))
