"""Deterministic controls. --emit imports the generator. --check never does."""
import argparse
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path

from host_tests import cones, links
from instance import load, require
from verify import check

HERE = Path(__file__).resolve().parent


def examples():
    def side(n, edges, keep=None):
        case = {'side': {'cap': 4, 'n': n, 'edges': [list(e) for e in sorted(edges)]}}
        if keep is not None:
            case['keep'] = [keep]
        return case

    for a in (3, 4):
        E = set(product(range(a), range(a, a+3)))
        name = 'iso33' if a == 3 else '43'
        yield name, side(7, E)
        yield name + '-edge', side(7, E - {(0, a)})
        if a == 3:
            yield name + '+edge', side(7, E | {(0, 6)})
    yield '42', side(6, product(range(4), (4, 5)), {'rows': [15, 15], 'L': 0})
    yield 'cycle7+iso', side(8, {(i, i+1) for i in range(6)} | {(0, 6)})
    for n in (11, 13):
        E = {(u, v) for u, v in combinations(range(n), 2) if v-u in (1, 5, 8, 12)}
        yield 'switch' + str(n), side(n, E)
    for j, link in enumerate(links()):
        yield 'cone' + str(j), {'host': cones(link)}


def report(name, data, proof):
    result = check(data, proof, census=not name.startswith('cone'))
    require(result['unknown'] == 0, 'unresolved control')
    for i, r in enumerate(result['sides']):
        c = Counter(r['counts'])
        fmt = lambda v: v['exact_classes'] + '/' + v['budgets'] + '/' + str(v['price'])
        print(name, i, r['pair'], fmt(r['free']), fmt(r['keep']) if 'keep' in r else '.',
              *(c[k] for k in COUNTS))
    return result


COUNTS = ('branches', 'triangles', 'overflows', 'valid', 'independent', 'rows',
          'invalid_pair', 'tables', 'tuples', 'lower', 'unknown')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--emit', action='store_true')
    mode.add_argument('--check', metavar='FILE')
    args = parser.parse_args()
    controls = dict(examples())
    if args.emit:
        from search import search
        out = {k: search(d, census=not k.startswith('cone')) for k, d in controls.items()}
        print(json.dumps(out, separators=(',', ':')))
        return
    proofs = load(args.check)
    require(type(proofs) is dict and proofs.keys() == controls.keys(), 'suite coverage')
    print('name sign pair free keep', *COUNTS)
    results = [report(k, d, proofs[k]) for k, d in controls.items()]
    mixed = report('Mixed', load(HERE/'Mixed.json'), load(HERE/'MixedProof.json'))
    results.append(mixed)
    require([r['free']['price'] for r in mixed['sides']] == [2, 3] and
            mixed['sides'][0]['keep']['price'] == 3 and
            [r['pair'] for r in mixed['sides']] == ['+', '-'], 'separation')
    totals = Counter()
    for r in results:
        for s in r['sides']:
            totals.update(s['counts'])
    print('instances sides', len(results), sum(len(r['sides']) for r in results))
    print('totals', *(totals[k] for k in COUNTS))
    print('Mixed successful edit sets, one witness per set')
    for leaf in load(HERE/'MixedProof.json')['sides'][0]['free/EI']:
        if type(leaf) is dict:
            print(leaf['edit'], leaf['rows'], leaf['L'])


if __name__ == '__main__':
    main()
