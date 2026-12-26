"""Research replay of local necessary conditions for supports 23 and 24 at order 93.

The order-23 Lean proof checks a relaxation of the link test below. Replay both
versions independently. The additional order-24 projection is research only.
"""
from functools import lru_cache
import re

from ReplayCap94 import ROOT, parse


def exterior_credits(h, z):
    """Upper bound the private credits from h, pool size and the core floor."""
    path = ROOT / "order67_lean/comparisonfloors/Small.lean"
    text = path.read_text(encoding="utf-8")
    floor = parse(re.search(rf"def core{h} : List Nat := (\[.*?\])", text)[1])[z]
    budget = h*z - 2*floor
    assert budget >= 0
    costs = []
    for p in range(h+2):
        room = h+1-p
        free = 2*h+1 if p == h else room*(room+3)//2 + p*(h+2-p)
        costs.append((max(0, z-free), max(3, p)))
    best = [0]*(budget+1)
    for _ in range(15-h):
        best = [max(best[j-c]+credit for c,credit in costs if c <= j)
                for j in range(budget+1)]
    return best[-1]


def exterior():
    bounds = [exterior_credits(4, z) for z in range(7,14)]
    print("Eleven-link private credits:", bounds, flush=True)
    assert bounds == [55, 52, 49, 46, 40, 35, 33]
    assert [z for z,b in enumerate(bounds, 7) if 2*z+b >= 69] == [7]
    # h=6 at a nine with 69 exterior positions.
    nine = [exterior_credits(6, z) for z in range(21,24)]
    print("Nine-link private credits:", nine, flush=True)
    assert nine == [47, 45, 38]
    assert all(63 + 2*z+b - 138 <= 14 for z,b in enumerate(nine, 21))


def charts():
    path = ROOT / "order67_lean"
    text = (path / "lowerdensity/SmallData.lean").read_text(encoding="utf-8")
    small = [parse(r) for r in re.findall(r"def link\d+ : Case := ⟨(\[.*?\]),", text)]
    # tenAtlas = atlas is checked by the original SmallCensusTenData module.
    text = (path / "master/SmallCensusTenData.lean").read_text(encoding="utf-8")
    atlas = int(re.search(r"def tenAtlas : Nat := (0x[0-9a-fA-F]+)", text)[1], 16)
    tens = []
    while atlas:
        tens.append([(atlas >> (10*i)) & 1023 for i in range(10)])
        atlas >>= 100
    rows = [[r for r in small if len(r) == d] for d in (8, 9)] + [tens]
    assert list(map(len, rows)) == [7, 61, 882]
    return rows


def subsets(s):
    t = s
    while True:
        yield t
        if not t:
            return
        t = (t-1) & s


def hits(rows, *, singleton=False):
    d = len(rows)
    full = (1 << d) - 1
    inside = [0]*(full+1)
    for s in range(1, full+1):
        i = s.bit_length()-1
        rest = s ^ (1 << i)
        inside[s] = inside[rest] + (rows[i] & rest).bit_count()
    for i, r in enumerate(rows):
        assert 0 <= r <= full and not (r >> i & 1)
        assert all((r >> j & 1) == (rows[j] >> i & 1) for j in range(d))

    @lru_cache(None)
    def firm(s):
        return s.bit_count() >= 8 and all(inside[a] + inside[s ^ a] >= 2 for a in subsets(s))

    # For a missing set z, any survivor having one exit must be a ten.
    # Check the payment lower bound with the actual counts in z below.
    candidates = []
    for z in range(1,full+1):
        cost = 60 + d + 8*z.bit_count() - inside[z]
        if cost - z.bit_count() > 106:
            continue
        need = 0
        for i,r in enumerate(rows):
            if z >> i & 1:
                continue
            exits = (z & r).bit_count()
            if exits > 1:
                break
            if exits:
                need |= 1 << i
        else:
            candidates.append((z,need,cost))
    limit = (15, 13, 10)[d-8]
    for lights in range(full+1):
        l = lights.bit_count()
        if not singleton and d == 8 and any(lights >> i & 1 and (lights & r).bit_count() > 1
                          for i,r in enumerate(rows)):
            continue
        # A kept centre loses the selected position and the closure
        # under adjacent lights. The complement must contain a firm link.
        kept = 0
        if d > 8:
            for i,r in enumerate(rows):
                z = (1 << i) | (r & lights)
                if d == 10 and (r & lights).bit_count() == 1:
                    j = (r & lights).bit_length()-1
                    z |= rows[j] & lights
                # The kernel only checks a cut after removing the selected slot.
                absent = 1 << i if singleton else z
                if z.bit_count() <= d-8 and firm(full ^ absent):
                    kept |= 1 << i
        possible = kept
        losses = []
        for z,need,cost in candidates:
            if lights & ~z == 0 and cost-l <= 106:
                possible |= z
                losses.append((z, need, 106+l-cost))
        if possible != full:
            continue
        for tens in subsets(full ^ lights):
            t = tens.bit_count()
            n = d-l-t
            if n + 2*t > (9 if d == 10 and t else limit):
                continue
            covered = kept
            for z,need,room in losses:
                if not (need & ~tens) and (tens & z).bit_count() <= room:
                    covered |= z
            if covered == full:
                nines = full ^ lights ^ tens
                lt = inside[lights | tens] - inside[lights] - inside[tens]
                nt = inside[nines | tens] - inside[nines] - inside[tens]
                yield inside[full], n, t, lt, nt, inside[tens]


def order24_projection():
    # Additional exterior and eleven-link tests from the research note.
    from ReplayWitness93 import projected
    results = {}
    for e, profiles in projected(24).items():
        keep = {}
        for l, n, t, b in profiles:
            if 11*e + 3*t + 9*b > 384 or 4*l > 6*t + 10*b:
                continue
            if b and (l < 4 or n < 5 or 4*b > 8*l or 5*b > 9*n):
                continue
            keep.setdefault(b, []).append(l)
        if keep:
            results[e] = keep
    assert set(results) == {24, 26, 28, 30, 32}
    for e, keep in sorted(results.items()):
        assert set(keep) == set(range(len(keep)))
        intervals = []
        for b in sorted(keep):
            row = sorted(keep[b])
            assert row == list(range(row[0], row[-1]+1))
            intervals.append((row[0], row[-1]))
        print("q=24", e, intervals, flush=True)


def census(singleton=False):
    print('Singleton cuts' if singleton else 'Full closure cuts', flush=True)
    for d,links in enumerate(charts(), start=8):
        differences = []
        for rows in links:
            for u,n,t,lt,nt,tt in hits(rows, singleton=singleton):
                if d == 8:
                    differences.append(2*u + 54 - 2*nt - 30*tt)
                elif d == 9:
                    differences.append(2*u + 2*lt - 12 - 4*t)
                else:
                    differences.append(2*u + 4*n + 15*lt - 80)
        print(d, len(links), len(differences), max(differences),flush=True)
        assert len(differences) == {8: 480, 9: 116, 10: 130 if singleton else 76}[d]
        assert max(differences) == 0


if __name__ == "__main__":
    exterior()
    census()
    census(singleton=True)
    order24_projection()
