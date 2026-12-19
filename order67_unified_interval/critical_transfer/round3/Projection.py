"""Apply only the marked edge cap to the pinned post-Hall projection."""
import csv
import gzip
from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys


def main(out):
    source = Path(__file__).resolve().parents[2]/'integration'/'Latest.csv.gz'
    if sha256(source.read_bytes()).hexdigest() != '4cd90c7e1153acdc5fa9fce08516b30556be0a273d5fd4b0623440faa5db5485':
        raise ValueError('Choose the pinned 35a58112dc projection for this replay')
    caps = {25: 28, 26: 32, 27: 38, 28: 42, 29: 48}
    with gzip.open(source, 'rt', newline='') as src:
        rows = [tuple(int(r[k]) for k in ('H', 'a', 'E', 'D', 'e', 'j'))
                for r in csv.DictReader(src) if int(r['e']) <= caps.get(int(r['a']), 999)]
    assert len(set(rows)) == len(rows) == 39502
    keep = [r for r in rows if r[1] != 25 or r[4] <= 22]
    cuts = sorted(set(rows)-set(keep))
    with out.open('w', newline='') as f:
        w = csv.writer(f, lineterminator='\n')
        w.writerow(['H', 'a', 'E', 'D', 'e', 'j'])
        w.writerows(cuts)

    def stats(rs):
        return tuple(len({r[:i] for r in rs}) for i in (3, 4, 6))

    assert stats(rows) == (390, 6551, 39502)
    print('H, groups/states/records before, after')
    for h in [*range(34, 43), None]:
        print(h or 'all', *(stats([r for r in rs if not h or r[0] == h]) for rs in (rows, keep)))
    seen = set(rows)
    joint = source.parent/'round3'/'v1'/'Joint.csv.gz'
    assert sha256(joint.read_bytes()).hexdigest() == '4c1924dc66d47be71d038db0714a478c2cdfdfcade0cf9ee07667ae0354d5078'
    with gzip.open(joint, 'rt', newline='') as src:
        later = [tuple(int(r[k]) for k in ('H', 'a', 'E', 'D', 'e', 'j'))
                 for r in csv.DictReader(src)]
    assert set(later) <= seen and stats(later) == (388, 6460, 38190)
    print('Joint v1', stats(later), stats(set(later)-set(cuts)))
    for cap in [28, 26, 24, 22]:
        passed = [r for r in rows if r[1] != 25 or r[4] <= cap]
        print('Cap', cap, stats(passed), 'H=42', stats([r for r in passed if r[0]==42]))
    print('Removed records by union excess', sorted(Counter(r[2] for r in cuts).items()))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    main(Path(sys.argv[1]))
