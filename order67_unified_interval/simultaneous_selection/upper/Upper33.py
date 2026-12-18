"""Integer certificates at H=33, before any increase of the high count."""
from pathlib import Path
import json
import sys

if not __debug__:
    raise SystemExit('Enable assertions')
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT/'order67_lower33'))
import Upper32 as U
V = U.V


def columns(rows, low, high, H=33):
    """Build only the legacy contact and weighted comparison columns."""
    saved = V.CASES, V.deletion_table, V.B.losses, V.S.table, V.S.H, V.S.L
    try:
        V.CASES = {**V.CASES, H: []}
        V.deletion_table = rows
        assert high > 30  # suppress automatic H=30/31 high-root rows
        return V.system(H, low, high, 24, 34)
    finally:
        V.CASES, V.deletion_table, V.B.losses, V.S.table, V.S.H, V.S.L = saved


def contact_cap(H=33):
    # No comparison, no deletion table and no preliminary cap on e.
    def endpoints():
        return [(t, 18, d, 0) for t in range(24, 35) for d in (18, 5*t)]
    model = columns(endpoints, 14, 100,H)
    model.eq.remove('e')
    model.target = 62000
    old, model.cols = model.cols, []
    for v, _, c in old:
        coeff = c.pop('e', 0)
        if v[0] == 'cut':
            c['dense'] = 5*v[1]
            coeff = 0
        model.add(v, 1000*coeff, c)
    model.keys.remove('e')
    model.start = len(model.cols)
    return model


def verify(label, model):
    print(label, end=' ', flush=True)
    return model.verify(json.loads((HERE/(label+'.json')).read_text()))


if __name__ == '__main__':
    verify('cap', contact_cap())
    U.check_links()
    verify('tail', columns(U.table, 48, 60))
    print('H=33 noncolourable: induced internal excess e <= 46.')
