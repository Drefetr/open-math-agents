"""Audit the isolated edit screen after the Original5 crossing mask."""
from collections import Counter
from pathlib import Path
import csv
import gzip
import Board
from Edits import reason

ROOT = Path(__file__).resolve().parents[2]


def main():
    Board.main()
    with (ROOT / 'simultaneous_selection/transition/Original5.csv').open() as f:
        parents = {r['id']: r for r in csv.DictReader(f) if r['outcome'] == 'open'}
    count, tight, survivors = Counter(), Counter(), set()
    with gzip.open(ROOT / 'integration/Transport.csv.gz', 'rt') as f:
        for row in csv.DictReader(f):
            v = parents.get(row['id'])
            if v is None:
                continue
            if row['c0'] not in v['m0'].split('|'):
                count['m0'] += 1
                continue
            t = {k:int(x) for k,x in row.items()}
            code = reason(int(v['e0']), *(t[k] for k in 'e c0 c support plusAA plusAO'.split()))
            count[code or 'pass'] += 1
            if not code:
                survivors.add(row['id'])
            if all(2*(t[key] - t['E']) == 124 + 7*(67 - t['a'] - t[side])
                   for side,key in [('H','minX'), ('reverseH','reverseMinX')]):
                tight[t['H'],code or 'pass'] += 1
    assert survivors == set(parents) and len(parents) == 119
    assert count == {'m0':300, 'split':25039, 'board':13225, 'positive-chords':8625,
                     'negative-chords':1659, 'star':450, 'shared-negative':400, 'pass':86231}
    assert tight == {(40,'pass'):64, (40,'split'):21, (37,'pass'):1}
    print('First failure', count)
    print('Doubly tight before any new floor', tight)


if __name__ == '__main__':
    main()
