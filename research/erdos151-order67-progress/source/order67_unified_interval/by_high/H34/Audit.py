"""Audit the former inc row. These diagnostics are separate from the exclusion."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import gzip
import json
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
SOURCE = Path(__file__).resolve().parents[2] / 'inactive_recurrence/round5'
sys.path.insert(0, str(SOURCE))
import Refine
import Last
import End


def example():
    # A local test of the repair argument, with both centres saturated.
    P, Q = 'ABCDEFGH', 'IJKLMNOP'
    vertices = 'vyabuwxzrs' + P + Q
    adj = {v: set() for v in vertices}

    def join(X, Y):
        for x, y in product(X, Y):
            adj[x].add(y)
            adj[y].add(x)

    join('v', 'yabuw' + P)
    join('y', 'abxz' + Q)
    for x, y in 'ax bz wx wz xz ur us rs ra sb'.split():
        join(x, y)
    join(Q, P + 'w')
    join(P[:4], 'r')
    join(P[4:], 's')
    assert len(adj) == 26 and max(map(len, adj.values())) == 13
    assert len(adj['v']) == len(adj['y']) == 13
    forbidden = []
    for x, y in combinations(vertices, 2):
        if y not in adj[x]:
            continue
        common = adj[x] & adj[y]
        assert all(not adj[z] & common for z in common)  # no K4
        if not common:
            forbidden.append({x, y})
        else:
            forbidden.extend({x, y, z} for z in common)

    def safe14(start, chosen):
        if len(chosen) == 14:
            return True
        for i in range(start, len(vertices) + len(chosen) - 13):
            trial = chosen | {vertices[i]}
            if not any(f <= trial for f in by_vertex[vertices[i]]) and safe14(i+1, trial):
                return True
        return False

    by_vertex = {v: [f for f in forbidden if v in f] for v in adj}
    assert not safe14(0, set())
    bare = {v: {w for w in adj[v] if not adj[v] & adj[w]} for v in adj}
    positive = {v for v in adj if bare[v] != adj[v]}
    assert bare['v'] & positive == set('wu') and not bare['y'] & positive
    for x, a in [('x', 'a'), ('z', 'b')]:
        common = adj[x] & adj['v']
        assert common == set('yw' + a) and not common & bare[x]
        assert adj['y'] & common == {a} and not adj['w'] & common
    assert 'z' in adj['x']
    assert adj['v'] & adj['x'] & adj['z'] == set('yw')
    assert adj['y'] & adj['u'] == {'v'} and 'v' in bare['u']
    print('Local example verified. A bare witness and a reversed bare repair share a marked edge.')


def exposure():
    # The hR correction affects entries, never label order. One model
    # per structure suffices to locate the old row in each dense vector.
    def data(name):
        return json.loads(gzip.decompress((SOURCE / (name + '.json.gz')).read_bytes()))

    for name, expected in [('Fixed', (130, 101)), ('Last', (154, 81)), ('End', (34, 18))]:
        positions = {}
        used = Counter()
        for row in data(name):
            if name == 'End':
                args, p = row
                key = (args[2], args[-2], args[-1])
                seq = [('angle', p)]
            else:
                k, x, *rest, seq = row
                if not seq:
                    continue
                m, U, base = Refine.config(k, x)
                key = (m, *rest)
            if key not in positions:
                if name == 'End':
                    model = End.system_end(*args)
                elif name == 'Last':
                    model = Last.last(k, x, U, 27, *rest)
                else:
                    model = Refine.setup(m, U, 25 if m else 27, base)
                positions[key] = len(model[2]), model[2].index('inc')
            n, j = positions[key]
            for _, price in seq:
                assert len(price) == n
                used[price[j] != 0] += 1
        assert (sum(used.values()), used[True]) == expected
        print(name, used[True], 'nonzero inc weights out of', sum(used.values()))


if __name__ == '__main__':
    example()
    exposure()
