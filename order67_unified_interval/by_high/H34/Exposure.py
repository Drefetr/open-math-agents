"""Optional diagnostics at c53a340. Neither endpoint is a premise of Lower.py."""
from collections import Counter
import csv
import gzip
import json
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError('Enable assertions')
HERE = Path(__file__).resolve().parent
H36, H37 = HERE.parent / 'H36', HERE.parent / 'H37'
sys.path.insert(0, str(H36))
import Prices as P
from Final import end


def data(path):
    return json.loads(gzip.decompress(path.read_bytes()))


def test36():
    shared, roots = P.read()
    long, single, doubles = data(H36 / 'Closure.json.gz')
    # Labels depend on the class counts and stage. Rebuild once per group.
    counts = Counter()
    stages = [(P.basis, shared.items()), (P.sharpen, roots.items()),
              (P.detailed, long), (P.summed, single)]
    for i, (model, groups) in enumerate(stages):
        for key, chain in groups:
            group = (31, 0, 1, 1) if i == 3 else key
            if not chain:
                continue
            labels = model(*group, *chain[0][:-2])[1]
            for *_, price in chain:
                assert len(labels) == len(price)
                counts[i] += int(price[labels.index('inc')] != 0)
                counts[i, 'all'] += 1

    with (H36 / 'Final.csv').open() as f:
        final = {(int(r['X']), int(r['K'])): int(r['margin']) for r in csv.DictReader(f)}
    for x, k, b, price in doubles:
        v = P.params((31, 24, 24, 24, 1), x, 0, 0, 0, 0)
        model = end(31, 0, 1, 1, -v['upper'], b, 534, k)
        columns, labels, _, _ = model

        def margin(p):
            return P.value(P.planes(*model, p, 10**16), v)

        old = margin(price)
        assert old == final.pop((x, k)) and old > 0
        j = labels.index('inc')
        counts[4, 'all'] += 1
        if not price[j]:
            continue
        counts[4] += 1
        for tag, col in columns:
            if tag[0] in ('A', 'I', 'M') and 'inc' in col:
                h, R = tag[2:4]
                col['inc'] += h*max(0, R-1)
        changed = margin(price)
        zero = price.copy()
        zero[j] = 0
        absent = margin(zero)
        assert changed <= 0 and absent <= 0
        print('H36 X,K', x, k, 'B bounds old, hR, omitted',
              [-m//(2*10**16) for m in (old, changed, absent)])
    assert not final
    totals = [(counts[i], counts[i, 'all']) for i in range(5)]
    assert totals == [(101, 116), (18, 34), (0, 7), (5, 11), (11, 16)]
    print('H36 nonzero inc weights and stage totals', totals)


def test37():
    sys.path.insert(0, str(H37))
    import Contact
    prices = {tuple(g): seq for g, seq in data(H37 / 'Contact.json.gz')}
    group = (2, 13)
    labels = Contact.system(group)[1]
    assert all(len(p) == len(labels) for p in prices[group])
    assert any(p[labels.index('inc')] for p in prices[group])
    print('H37 nonzero inc weight at', group)


if __name__ == '__main__':
    test36()
    test37()
