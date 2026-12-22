"""Regenerate private-group inputs sufficient for the eight original Hall prices.

Run from integration/round3 with python3 -B Private.py. Optional argument:
path to order67_unified_interval, overriding location relative to this file.
"""
from hashlib import sha256
from pathlib import Path
from runpy import run_path
from subprocess import check_output, run
from sys import argv
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Enable assertions")

here = Path(__file__).resolve().parent
root = Path(argv[1]).resolve() if len(argv) > 1 else here.parents[1]
prior = root.parent / 'order67_exclude44'


def compile_run(source, data=b''):
    program = temp / 'verify'
    run(['g++', '-std=c++17', '-O3', source, '-o', program], check=True)
    return check_output([program], input=data)


def pinned(name, digest):
    path = prior / name
    assert sha256(path.read_bytes()).hexdigest() == digest, name
    return path


with TemporaryDirectory() as work:
    temp = Path(work)
    bases = pinned('privateBases.cpp', 'a80b1b2b5a5deb8ed7b3248afe5cea3db19a6e014613c725ccc07fd55a6397e9')
    graphs = compile_run(bases)
    assert sha256(graphs).hexdigest() == 'd1d89f5cbd77e807b6a9f0ccab4dd69488a6258cb379bbdbc998d0fdd60e7b33'
    print(compile_run(here / 'PrivateGroups.cpp', graphs).decode().strip())

    # Historical targets include 2 quads + 2 triples at order 7, four
    # quads at order 6 and six quads at order 5.
    source = pinned('fortyTwo.cpp', '76fca8c417055e515917439d23714190b2c44007ee0747e82ce0711c7261e580')
    out = compile_run(source)
    assert sha256(out).hexdigest() == '320f490a090f654d8a12a4c9e9914681f9ef4276a384dfdf313392a358eb8ba0'
    print('Historical fortyTwo.cpp output matched.')

    # Same finite search, new target. Branch through all edge choices.
    # Treat any complete consistent choice as a survivor (assertion failure).
    text = source.read_text()
    for old, new in [
        ('for(n=8;n>=5;n--)', 'for(n=7;n>=7;n--)'),
        ('target=16-2*n;length=(n==8?5:n==5?6:4);', 'target=1;length=10;'),
        ('if(n!=5)return true;', ''),
        ('if(r<0)return alpha(p);', 'if(r<0)return true;'),
    ]:
        assert text.count(old) == 1, old
        text = text.replace(old, new)
    extended = temp / 'seven.cpp'
    extended.write_text(text)
    out = compile_run(extended)
    rows = [list(map(int, line.split())) for line in out.splitlines()]
    assert [row[:2] for row in rows] == [[7, i] for i in range(1, 10)]
    assert [sum(col) for col in list(zip(*rows))[5:]] == [319575, 33508, 0]
    print('At order 7, one quad plus nine triples fails on all 319575 lists.')

# Deliberately leave the order-16 improvement out of the eight-price proof.
# P+r5 <= 8*5 there. Recompute every floor independently with this weakening.
hall = run_path(str(root / 'hall/Order67HallStreams.py'))
zmax = {8: 17, 9: 13, 10: 8, 11: 5, 12: 2, 13: 0}
bounds = {8: [21], 9: [18, 26, 30], 10: [24, 30, 33, 35], 11: [22, 26], 12: [], 13: []}
prices = hall['base'] + hall['fine']
assert len(prices) == 8
for a, U, V, *_ in prices:
    f = hall['floors'](a, U, V)
    for d, top in zmax.items():
        limits = bounds[d] + [d * min(5, 14-d)] * (top + 1 - len(bounds[d]))
        q0 = 67 - a - top
        assert f[d] == min(U * max(q, 2*q - c) + V*q for q, c in enumerate(limits, q0))
print('All 48 original Hall floors independently reproduced, using 40 at (8,16).')

from CrossingHall import floor
import csv
with (here/'CrossingHall.csv').open() as src:
    extra=list(csv.DictReader(src))
assert len(extra)==87
for row in extra:
    a,U,V=(int(row[k]) for k in ('a','U','V'))
    for d, top in zmax.items():
        limits = bounds[d] + [d * min(5, 14-d)] * (top + 1 - len(bounds[d]))
        q0 = 67 - a - top
        assert floor(a,d,U,V)==min(U*max(q,2*q-c)+V*q for q,c in enumerate(limits,q0))
print('All 522 crossing price floors reproduced with the same weakening.')
