"""Rebuild three inputs and compare the published repeated-anchor rows."""
import json
import sys
from pathlib import Path

from construct import build
from host import require
from verify import load

HERE = Path(__file__).resolve().parent
PRIOR = Path(sys.argv[1]).resolve()
source = PRIOR / '21-search'
pair = load(source / 'inputs/pair.json')


def same(name, obj):
    require(json.loads(json.dumps(obj)) == load(HERE / 'inputs' / (name+'.json')),
            'construction mismatch')
    print(name, 'host reconstructed')


same('eight', build(load(PRIOR / '14-fourrows/base.json')))
edges = {tuple(e) for e in pair['edges']}
signs = {tuple(t) for t in pair['sign']}
drop = {(11, v) for v in [41, 67, 68, 72, 73]}
drop.update((u, 65) for u in [23, 39, 40, 50, 56, 59])
drop.update((65, v) for v in [103, 104, 112, 113, 114, 119, 121, 122, 123, 126])
add = {(3, 65), (6, 103), (8, 103), (12, 157), (13, 158), (15, 65),
       (16, 65), (17, 65), (27, 132), (36, 104)}
extra = {(2, 65, 0), (3, 24, 1), (3, 65, 1), (11, 65, 1),
         (15, 65, 1), (16, 65, 1), (17, 65, 1), (24, 65, 0)}
same('pack', dict(pair, edges=sorted((edges-drop) | add), sign=sorted(signs | extra)))

small = [(0, 7), (5, 7), (0, 8), (3, 10), (2, 5), (6, 10), (6, 8),
         (2, 8), (0, 4), (0, 3), (2, 3), (3, 9), (7, 10), (5, 9),
         (1, 7), (1, 4), (5, 6), (1, 6), (8, 9), (2, 4), (1, 9)]
attach = [(1, 163), (1, 166), (2, 164), (2, 169), (2, 170),
          (5, 160), (5, 161), (5, 165), (159, 162)]
extension = set(attach) | {(160+i, 160+j) for i, j in small}
same('two', dict(pair, n=171, cap=54, terminal=list(range(171)),
                 edges=sorted((edges-{(1, 60)}) | extension)))

# The pinned cross.py replay checks the entire files, including all 32
# packings for the eligible controls. Check coverage and the actual
# fixed outside rows used in each of those 32 entries as well.
cross = load(HERE.parent / '24-synthesis/CrossProofs.json')
packs = {key: val['rows'] for key, val in cross.items() if key.endswith('/packing')}
count = 0
for name in ('edge', 'overlap', 'pair', 'pair2'):
    old = load(source / 'proofs' / (name+'.json'))
    for s in range(2):
        for d in range(2):
            for o in range(2):
                rows = packs[f'{name}/{s}/{d}/{o}/packing']
                require(rows[3:5] == old[f'{s}/{d}/bip']['rows'], 'outside colouring')
                count += 1
require(count == len(packs) == 32, 'fixed packing count')
print('eligible fixed packings', count)
