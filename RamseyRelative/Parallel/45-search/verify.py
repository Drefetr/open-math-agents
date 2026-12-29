"""Independent rr45 replay. Import neither the generator nor its graph routines."""
import argparse
from collections import Counter
from itertools import combinations, combinations_with_replacement
import json

from instance import load, parse, pairs, require


def integer(x):
    return type(x) is int


def subset(mask, n):
    return integer(mask) and 0 <= mask < (1 << n)


def domains(n, edges):
    # Enumerate the full Boolean ball by unordered label pairs and then classify.
    groups = {key: [] for key in ('0', 'E', 'I', 'EE', 'EI', 'II')}
    universe = sorted(combinations(range(n), 2), key=lambda e: e not in edges)
    for size in range(3):
        for edits in combinations(universe, size):
            kind = ''.join('E' if e in edges else 'I' for e in edits) or '0'
            groups[kind].append(edits)
    return groups


def edgemasks(edges):
    return {(1 << i) | (1 << j) for i, j in edges}


def reconstruct(n, cap, edges):
    # Append one vertex to the whole family on each smaller prefix.
    previous = [0]*n
    for u, v in edges:
        previous[v] |= 1 << u
    require(not any(previous[u] & previous[v] for u, v in edges), 'old triangle')
    independent = [0]
    for v, neighbours in enumerate(previous):
        ext = [r | (1 << v) for r in independent if not r & neighbours]
        require(all(x.bit_count() <= cap for x in ext), 'old cap')
        independent.extend(ext)
    ranks = {j: {t for t in independent if t.bit_count() == cap+1-j}
             for j in (1, 2, 3)}
    rows = [r for r in independent if not any(r & t == 0 for t in ranks[1])]
    return set(independent), ranks, rows


def works(deck, rows, graph):
    """Test the actual graph by every nonempty independent new subset."""
    independent, ranks, _ = deck
    if any(x not in independent for x in rows):
        return False
    edges = [p for b, p in enumerate(combinations(range(len(rows)), 2)) if graph >> b & 1]
    if len(edges) == 3 or any(rows[u] & rows[v] for u, v in edges):
        return False
    for sites in range(1, 1 << len(rows)):
        if any(sites >> i & sites >> j & 1 for i, j in edges):
            continue
        union = 0
        for i, row in enumerate(rows):
            if sites >> i & 1:
                union |= row
        if any(not t & union for t in ranks[sites.bit_count()]):
            return False
    return True


def row_input(obj, n, size):
    rows, graph = obj['rows'], obj['L']
    require(type(rows) is list and len(rows) == size and all(subset(x, n) for x in rows),
            'new rows')
    require(integer(graph) and 0 <= graph < (2 if size == 2 else 8), 'new edges')
    return rows, graph


def witness(obj, n, cap, edges, size, keep, kind=None, expected=None):
    require(type(obj) is dict and set(obj) == {'rows', 'L', 'edit'}, 'witness fields')
    change = pairs(obj['edit'], n)
    if expected is not None:
        require(change == set(expected), 'wrong edit branch')
    if kind is None:
        require(len(change) == 3, 'price-three witness cost')
    else:
        actual = 'E'*len(change & edges) + 'I'*len(change - edges)
        require((actual or '0') == kind, 'edit price or class')
    deck = reconstruct(n, cap, edges ^ change)
    rows, graph = row_input(obj, n, size)
    if keep is not None:
        require(rows[:2] == keep['rows'] and graph & 1 == keep['L'], 'lost fixed pair')
    require(works(deck, rows, graph), 'bad extension')
    return deck


def refute(leaf, deck, size, keep, counts):
    """Validate the row and pair tables. Expand all allowed site graphs."""
    _, ranks, rows = deck
    if leaf == 'fixed':
        require(keep is not None and not works(deck, keep['rows'], keep['L']),
                'fixed pair actually works')
        counts['invalid_pair'] += 1
        return
    require(type(leaf) is list and len(leaf) == 3, 'negative leaf')
    supplied, forced, lower = leaf
    require(all(type(field) is list for field in leaf), 'row tables')
    require(all(map(integer, supplied)) and supplied == rows, 'row coverage')
    m = len(rows)
    require(len(forced) == m and all(map(integer, forced)), 'force table')
    for i, a in enumerate(rows):
        mask = 0
        for j in range(i, m):
            if any(t & (a | rows[j]) == 0 for t in ranks[2]):
                mask |= 1 << j
        require(mask == forced[i], 'near table')
    require(all(type(x) is list and len(x) == 4 and all(map(integer, x))
                for x in lower), 'lower list')
    counts['tables'] += 1
    if keep is None:
        tuples = combinations_with_replacement(range(m), size)
    else:
        require(works(deck, keep['rows'], keep['L']), 'expected fixed rejection')
        a, b = map(rows.index, keep['rows'])
        tuples = ((a, b, k) for k in range(m))
    checked = 0
    for indices in tuples:
        counts['tuples'] += 1
        must, forbid = 0, 0
        for bit, (i, j) in enumerate(combinations(indices, 2)):
            if rows[i] & rows[j]:
                forbid |= 1 << bit
            if forced[min(i, j)] >> max(i, j) & 1:
                must |= 1 << bit
        for graph in reversed(range(2 if size == 2 else 7)):
            if keep is not None and graph & 1 != keep['L']:
                continue
            if graph & forbid or must & ~graph:
                continue
            require(size == 3 and graph == 0, 'surviving extension')
            require(checked < len(lower), 'missing lower')
            entry = lower[checked]
            require(tuple(entry[:3]) == indices and entry[3] in ranks[3] and
                    all(not rows[i] & entry[3] for i in indices), 'false lower')
            checked += 1
    require(checked == len(lower), 'extra lower')
    counts['lower'] += checked


def replay(side, keep, three, keep_three, proof, census):
    n, cap = side['n'], side['cap']
    edges = pairs(side['edges'], n)
    start = reconstruct(n, cap, edges)
    if keep is not None:
        require(set(keep) == {'rows', 'L'}, 'prescription')
        require(works(start, *row_input(keep, n, 2)), 'prescribed pair fails unedited')
    if three is not None:
        witness(three, n, cap, edges, 3, None)

    if keep_three is not None:
        witness(keep_three, n, cap, edges, 3, keep)
    groups = domains(n, edges)
    tests = {'pair': ('0', 2, None)}
    for k in groups:
        tests['free/' + k] = k, 3, None
        if keep is not None:
            tests['keep/' + k] = k, 3, keep
    require(type(proof) is dict and set(proof) == set(tests), 'test coverage')
    verdict, positives = {}, {}
    counts = Counter()
    for key, (kind, size, fixed) in tests.items():
        test = proof[key]
        if test == '?':
            counts['unknown'] += 1
            verdict[key] = '?'
            continue
        if type(test) is dict:
            require(not census, 'incomplete census')
            branches = [(None, test)]
        else:
            require(type(test) is list and len(test) == len(groups[kind]), 'edit coverage')
            branches = zip(groups[kind], test)
        wins = 0
        for changes, leaf in branches:
            counts['branches'] += 1
            if type(leaf) is dict:
                deck = witness(leaf, n, cap, edges, size, fixed, kind, changes)
                wins += 1
            else:
                old = edges.symmetric_difference(changes)
                if integer(leaf):
                    mask = abs(leaf)
                    require(subset(mask, n), 'bad old labels')
                    if leaf < 0:
                        require(mask.bit_count() == 3 and
                                sum(e & mask == e for e in edgemasks(old)) == 3,
                                'false triangle')
                        counts['triangles'] += 1
                    else:
                        require(mask.bit_count() == cap+1 and
                                not any(e & mask == e for e in edgemasks(old)),
                                'false overflow')
                        counts['overflows'] += 1
                    continue
                deck = reconstruct(n, cap, old)
                refute(leaf, deck, size, fixed, counts)
            counts['valid'] += 1
            counts['independent'] += len(deck[0])
            counts['rows'] += len(deck[2])
        positives[key] = wins
        verdict[key] = '+' if wins else '-'
    result = {'pair': verdict['pair']}
    for prefix in ['free'] + (['keep'] if keep is not None else []):
        values = ''.join(verdict[prefix + '/' + k] for k in groups)
        budgets = ''.join(disjunction(values[:i]) for i in (1, 3, 6))
        result[prefix] = {'exact_classes': values, 'budgets': budgets}
        if budgets == '---':
            upper = (three or keep_three) if prefix == 'free' else keep_three
            result[prefix]['price'] = 3 if upper is not None else '>2'
        elif '?' not in budgets:
            result[prefix]['price'] = budgets.index('+')
    result['witnesses'] = positives
    result['counts'] = dict(counts)
    return result


def disjunction(signs):
    return '+' if '+' in signs else '?' if '?' in signs else '-'


def check(data, proof, census=False):
    if proof == '?':
        return {'unknown': 1}
    mode, cases = parse(data)
    require(type(proof) is dict and set(proof) == {'format', 'mode', 'sides'}
            and proof['format'] == 'rr45-v1' and proof['mode'] == mode, 'header')
    require(type(proof['sides']) is list and len(proof['sides']) == len(cases), 'side coverage')
    rows = [replay(*case, cert, census) for case, cert in zip(cases, proof['sides'])]
    premise = disjunction([r['pair'] for r in rows])
    budgets = ''.join(disjunction([r['free']['budgets'][b] for r in rows]) for b in range(3))
    report = {'mode': mode, 'sides': rows, 'pair': premise, 'budgets': budgets,
              'unknown': sum(r['counts'].get('unknown', 0) for r in rows)}
    if mode == 'genuine':
        if premise != '+':
            report['this_signing'] = 'no pair' if premise == '-' else 'unknown'
        else:
            report['this_signing'] = {'+': 'success', '-': 'counterexample',
                                      '?': 'unknown'}[budgets[-1]]
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input')
    parser.add_argument('certificate')
    parser.add_argument('--census', action='store_true', help='require full edit lists')
    args = parser.parse_args()
    try:
        result = check(load(args.input), load(args.certificate), args.census)
    except (RecursionError, TimeoutError):
        parser.exit(2, 'UNKNOWN resource limit\n')
    except ValueError as error:
        parser.exit(1, f'rejected {error}\n')
    print(json.dumps(result, indent=2))
    if result['unknown']:
        parser.exit(2, 'UNKNOWN incomplete tests\n')
