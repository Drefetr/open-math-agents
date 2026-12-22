"""Join the endpoint certificates to the exact Round 5 masks after replay."""
import csv
import gzip
from pathlib import Path

if not __debug__:
    raise RuntimeError('Enable assertions')
ROOT = Path(__file__).resolve().parents[2]
BASE = ROOT / 'integration/round5'
KEY = ('H', 'a', 'E', 'D', 'e', 'j')


def masks(path, field, first):
    opener = gzip.open if path.suffix == '.gz' else open
    out = {}
    with opener(path, 'rt', newline='') as f:
        for row in csv.DictReader(f):
            k = tuple(int(row[i]) for i in KEY)
            assert k[0] >= first
            if k[0] != first:
                continue
            assert k not in out
            out[k] = int(row[field])
            assert out[k] >= 0
    return out


def counts(m):
    return len(m), sum(v.bit_count() for v in m.values())


def check():
    src = BASE / 'Records.csv.gz'
    a2 = ROOT / 'inactive_recurrence/round5/Records.csv'
    before = masks(src, 'input_Xmask', 34)
    retained = masks(src, 'retained_Xmask', 34)
    assert counts(before) == (772, 3666)
    assert set(before) == set(retained)
    assert all(before[k] and v & ~before[k] == 0 for k, v in retained.items())
    live = {k: v for k, v in retained.items() if v}
    assert counts(live) == (739, 3448)
    assert masks(a2, 'input_Xmask', 34) == live
    assert masks(a2, 'retained_Xmask', 34) == dict.fromkeys(live, 0)
    print('H34', counts(before), 'after floor', counts(live), 'remaining 0')
    reduced = masks(BASE / 'update/Reduced.csv.gz', 'Xmask', 35)
    assert counts(reduced) == (579, 3140) and all(reduced.values())
    assert masks(ROOT / 'by_high/H35/Removed.csv', 'removed_Xmask', 35) == reduced
    assert not masks(ROOT / 'by_high/H35/Residual.csv', 'Xmask', 35)
    print('H35', counts(reduced), 'remaining 0')
    print('Under the earlier reduced lower bound 34 and the replayed exclusions, H >= 36.')


if __name__ == '__main__':
    check()
