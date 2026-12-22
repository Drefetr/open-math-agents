"""Original H=33, a=32. See Pair.md and Boards.md. Integer replay only."""
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'transition'))
from Layer import pay, compute
from Pages import positive, read

if not __debug__:
    raise SystemExit("Enable assertions")


def comparison(v):
    """Aggregate the singleton slacks in the two new comparisons."""
    _, d, b, t, k, active, r, j, s = v
    # Bare edges and uv are kept twice. Only edges meeting A are single.
    both = b + int(not active and b < 6)
    single = d - b if active else j
    assert both + single <= d
    full, exterior = pay(32, active, both, single, r, j, 18)
    if not single and d != b and r and both >= 10:
        # This common neighbourhood is new. Undo the extra bare-contact
        # term in Layer.pay, retaining only E + 8r and the floor difference.
        n = 32 - r
        z = (17, 8, 3, 0)[both - 10]
        beta = min(195 - 14 * both, n + z, (14 - both) * both + 2 * z)
        undo = 4 * max(0, 2 * n - beta)
        full += undo
        exterior += undo
    return full, exterior


def model():
    M = positive(1368)
    old, M.cols = M.cols, []
    M.target = 0
    M.rhs.update(bookmin=1, bookmax=-12, ext=-5)
    M.keys += ['ext', 'loose', 'outer']
    for v, _, c in old:
        if v[0] == 'vertex':
            _, d, b, t, k, active, r, j, s = v
            if b >= 6:
                if s not in (0, 2) or d - b != j + s or j > 5:
                    continue
                c['ext'] = -j
            elif not active:
                assert s == 1
                if j > 5:
                    continue
            c['loose'], c['outer'] = comparison(v)
        # The triple selection objective is unused.
        M.add(v, 0, c)
    return M


def replay():
    parents = {int(v['id']): tuple(int(v[k]) for k in ('a', 'e0', 'D0'))
               for v in read('Original5') if v['outcome'] == 'open' and v['a'] == '32'}
    assert parents == {424: (32, 18, 22), 425: (32, 18, 23)}
    M = model()
    P = json.loads((HERE / 'Pair.json').read_text())
    assert len(set(map(str, M.keys))) == len(M.keys)
    scores = compute(M, P)
    cuts = {i: scores[key] for i, key in parents.items()}
    print('Columns', len(M.cols), 'corrected numerators', cuts)
    assert cuts == {424: -124467733895, 425: -162057732337}
    return cuts


if __name__ == '__main__':
    replay()
