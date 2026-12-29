"""Cross-check the 14 seed and 21 fixtures under tests from 15, 17, 18 and 23."""
from itertools import combinations
from pathlib import Path
import json
import sys

base = Path(sys.argv[1]).resolve()
src = base / '21-search'
sys.path.insert(0, str(src))
from host import bits, free, pack, read_host, require
from search import Traces, independent, prove, search
from verify import load, ranks, replay, check, connected, CUT
from pairs import build

# An optional second argument generates the new certificates at a fresh path.
# With only the overlay argument all new witnesses and negative trees are replayed.
generate = len(sys.argv) == 3
records = {} if generate else load(Path(__file__).with_name("CrossProofs.json"))
seen = set()


def proof_for(key, generator):
    require(key not in seen, 'duplicate test')
    seen.add(key)
    if generate:
        records[key] = generator()
    require('unknown' not in records[key], 'inconclusive result')
    return records[key]


def hit(row, traces):
    return all(row & t for t in traces)


def complete(H, F, P, C, deck):
    """Recover the 18 list by six-site masks, independently of whole-side enumeration."""
    full = set()
    for k in range(1, 7):
        for selected in combinations(bits(F ^ P), k):
            if not free(H, pack(selected)):
                continue
            require(k <= 3, 'old matching')
            forbid = 0
            for i in selected:
                forbid |= H[i]
            full.update(pack(selected) | t for t in deck[C-k] if not t & forbid)
    require(full == set(independent(H, F, C)), 'whole-side list')
    return full


def run(name, data, proofs):
    h = read_host(data)
    P, C = h['P'], h['cap']
    print(name, 'N', h['N'], 'C', C)
    for s, (g, shores, H) in enumerate(h['sides']):
        idx = Traces(g, P, (C-1, C-2, C-3))
        top, near, lower = idx.deck.values()
        full = complete(H, h['F'], P, C, idx.deck)
        replay(proofs[f'{s}/whole'], H, h['F'], h['F'], 1, (), {}, {1:C}, {C:full})
        whole = proofs[f'{s}/whole']['rows'][0]
        require(hit(whole, full), 'extension')
        print(' sign', s, 'connected', connected(g, P), 'ranks', *map(len, idx.deck.values()),
              'C-sets', len(full), 'whole row', *bits(whole))
        for d, (a, z) in enumerate(shores):
            prefix = f'{s}/{d}'
            bp = proofs[prefix+'/bip']
            if 'rows' in bp:
                Y, V = bp['rows']
                require(not (Y | V) & (a | z) and hit(Y | V, top), 'support')
                require(free(g, Y) and free(g, V), 'bipartition')
            for o, (x, y) in enumerate(((a, z), (z, a))):
                key = f'{prefix}/{o}'
                # First gate of 15. Only V is allowed to meet these demands outside y.
                demands = [(1,C-1), (3,C-2)]
                near0 = [t for t in near if not t & x]
                # Keep the two fixed anchors, with the sole disjointness edge to y.
                fixed = {1:x, 2:y}
                edges = ((0,2),)
                result = proof_for(f'{name}/{key}/gate',
                                   lambda: prove(idx, 3, edges, demands, fixed, P, 0))
                verdict = replay(result, g, P, P, 3, edges, fixed, dict(demands), idx.deck)
                if verdict == '+':
                    require(hit(result['rows'][0], near0), '15 near')
                empty = proofs[key+'/empty']
                status = replay(empty, g, P, P, 7, CUT, {0:x,1:0,2:y,6:0}, ranks(C,CUT), idx.deck)
                if status == '+':
                    _, _, _, u, v, w, _ = empty['rows']
                    require(verdict == '+' and all(hit(row, top) for row in (u,v,w))
                            and not v & (u | y | w) and hit(x | v, near) and hit(u | w, near)
                            and hit(x | y | u | w, lower), '23 tests')
                packing = '.'
                if 'rows' in bp:
                    # Fixed support from 21, repeated-anchor packing of 17 §1.
                    edges = tuple((i,j) for i in range(3) for j in (3,4)) + ((0,5),(1,6),(5,6))
                    fixed = {0:x,1:x,2:y,3:Y,4:V}
                    tests = ranks(C, edges)
                    result = proof_for(f'{name}/{key}/packing',
                                       lambda: prove(idx, 7, edges, list(tests.items()), fixed, P, 0))
                    packing = replay(result, g, P, P, 7, edges, fixed, tests, idx.deck)
                    if packing == '+':
                        demand = [t for t in top if not t & Y or not t & V]
                        demand += [t for t in near if not t & (Y | V)]
                        require(all(hit(row, demand) for row in result['rows'][5:]), '17 packing')
                print(' ', key, '15-V', verdict, '23-empty', status, '17-repeat', packing, flush=True)


seed = load(base/'14-fourrows/base.json')
proof = proof_for('14-base/full', lambda: search(seed))
check(seed, proof)
run('14-base', seed, proof)
for name in ('edge', 'cycle5', 'overlap', 'pair', 'pair2'):
    data = build(2) if name == 'pair2' else load(src/'inputs'/(name+'.json'))
    run(name, data, load(src/'proofs'/(name+'.json')))

require(seen == records.keys(), 'certificate coverage')
if generate:
    with Path(sys.argv[2]).open('x') as f:
        json.dump(records, f, sort_keys=True, separators=(',', ':'))
        print(file=f)
