"""Reprice the existing cap 19/20/21 directions. No file generation or search.

Run python3 -B RamseyRelative/replay.py at repository root with NumPy.
The Cap21Research/replay.py dependency must precede this file on sys.path.
"""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from fractions import Fraction as F

import numpy as np
from energy import dp, refined_modes, scalar

ROOT = Path(__file__).resolve().parents[1]
SRC = {19: ROOT/'Cap19Research/AdaptiveClosure',
       20: ROOT/'Cap20Research', 21: ROOT/'Cap21Research'}
sys.path[:0] = [str(SRC[i]) for i in (21,19)] + [str(ROOT)]
from cert import Z
from comparison import pure_floor
import trajectory
import Cap20Research.replay as replay20
import reach176

TARGET = {19: (147,61,255936,27514,33,13,-10),
          20: (162,81,350064,35395,67,25,-15),
          21: (176,90,458911,113856,71,36,-18)}


def degrees():
    for c, src in SRC.items():
        lean = (src/'lean'/f'Comparison{c}.lean').read_text()
        stop, packed = re.search(r'if m < (\d+) then entry 0x([0-9A-F]+) m', lean).groups()
        stop, packed = int(stop), int(packed, 16)
        assert all(((packed >> (12*i)) & 4095) == pure_floor(c-1, i) for i in range(stop))
        assert pure_floor(c-1,stop) == 100000
        print('Checked', stop, 'packed child values for cap', c)
    for c,n,gap in ((19,147,19), (20,162,80), (21,176,92),
                     (21,173,1), (21,172,-30), (21,171,-55)):
        ds = [Z(c,n,d) for d in range(c+1)]
        assert min(ds) == ds[c] == gap
        print(f'C={c} n={n} degree minimum={gap:+d} at d={c}')


def discounts(c,n,cells):
    w, q, beta = c-8, 20, 16
    # A single schedule of maximum excess. Take row k at slack s-q-k.
    table = dp([w]*(n-q),n-q,q,beta)
    strong = dp([w]*(n-q),n-q,q,beta,menu=refined_modes)
    lines = [(0,2*w),(11,w),(q-1,beta-8)]
    slopes = {F(0)} | {F(b-d,z-a) for a,b in lines for z,d in lines if a<z and b>d}
    values = [(r,2*w-min(v+r*t for t,v in lines)) for r in slopes]
    def discounts_at(s,k):
        g = s-q-k
        old = w*(g//11) + (c-beta)*(g//19)
        potential = min(k*v+r*g for r,v in values)
        if (s+k)%151 == 0:
            assert 2*w*k - scalar([w]*k,g,q,beta)[0] == potential
        # Integer left-hand sides permit rounding the real discount down.
        projected = int(potential)
        joint, crossing = 2*w*k-table[k][g], 2*w*k-strong[k][g]
        assert 0 <= crossing <= joint <= min(old,projected)
        return old,projected,joint,crossing
    return np.array([discounts_at(int(s),int(k)) for s,k in cells], dtype=np.int64).T


def experiment(c):
    n,count,size,minimum,s,k,m = TARGET[c]
    data = json.loads((SRC[c]/f'prices{n}.json').read_text())
    if c == 19:
        dom, peaks = trajectory.Domain(), trajectory.PEAKS
    elif c == 20:
        dom = replay20.Domain()
        peaks = dom.peaks
    else:
        dom = reach176.Grid()
        peaks = dom.peaks
    items = data if c==21 else data['directions']
    assert len(items) == count
    disc = discounts(c,n,dom.cells)
    shape = (len(peaks),len(dom.cells))
    best = np.full((4,*shape),np.iinfo(np.int64).min)
    for item in items:
        if c == 21:
            base = dom.certificate(item)[1]
            prices = item['p']
        else:
            base = dom.margins(item)
            prices = item
        weights = np.array([prices.get('energy',0) + sum(
            v for j,v in prices.items() if j.startswith(('cs','ts')) and int(j[2:])>peak)
            for peak in peaks],dtype=np.int64)
        assert weights.min() >= 0
        assert (int(disc.max())*int(weights.max()) +
                max(abs(int(base.min())),abs(int(base.max())))) < 2**63
        for j in range(4):
            margin = base + weights[:,None]*(disc[0]-disc[j])
            np.maximum(best[j],margin,out=best[j])
    r,i = np.unravel_index(best[0].argmin(),shape)
    assert (best[0].size,best[0,r,i],*dom.cells[i],peaks[r]) == (size,minimum,s,k,m)
    assert (best[3]>=best[2]).all() and (best[2]>=best[:2]).all()
    for name,grid in zip(('archive','scalar','joint','crossing'),best):
        r,i = np.unravel_index(grid.argmin(),shape)
        print(f'C={c} {name:9s} minimum={grid[r,i]} at {(*dom.cells[i],peaks[r])} '
              f'better={int((grid>best[0]).sum())} worse={int((grid<best[0]).sum())} '
              f'uncovered={int((grid<=0).sum())}')
    print('extra improvements from crossing:',int((best[3]>best[2]).sum()),flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    if sys.argv[1:] == ['--originals']:
        for c,file in [(19,'trajectory.py'),(20,'replay.py'),(21,'reach176.py')]:
            subprocess.run([sys.executable,'-B',file],cwd=SRC[c],check=True,
                           env={**os.environ,'OPENBLAS_NUM_THREADS':'1'})
    elif len(sys.argv) != 1:
        raise SystemExit('Expected no options or --originals')
    else:
        degrees()
        for cap in TARGET:
            experiment(cap)
