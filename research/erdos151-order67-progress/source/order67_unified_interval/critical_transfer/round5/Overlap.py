"""Check the 25-set obstruction in Overlap.md. Builds only in a temp directory."""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
from subprocess import check_call, check_output
from tempfile import TemporaryDirectory
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
ROOT = Path(__file__).resolve().parents[2]


def pinned(name, expected):
    src = ROOT / name
    assert sha256(src.read_bytes()).hexdigest() == expected
    return src


source = pinned('integration/round4/Prices110.py',
                '90d408d532e40010734a4d1af4c0ab71f5266b0f250232f3cedea8480a7b0412')
sys.path.insert(0, str(source.parent))
from Prices110 import coverage, pay, raw


def clipped():
    first = pinned('active_contacts/round3/Weighted.cpp',
                   'cf14e6445c5e661d289512a62b7a220885e5e130a94f88e6db7dfa6d82a2ce85')
    second = pinned('hall/edge110/Weights110.cpp',
                    '6d6acd9d8a159508acddd960bcc095b4259e739124aa0331288bd625c3ffbca2')
    with TemporaryDirectory() as tmp:
        # Strengthen the six and seven floors only for B=3 at e_C=18.
        alt = Path(tmp) / 'profiles.cpp'
        alt.write_text(second.read_text().replace('B==2?11:10', '11').replace('B==2?14:11', '14'))
        for path, counts in ((first, (0, 1)), (alt, (2, 3))):
            exe = Path(tmp) / 'weights'
            check_call(['g++', '-std=c++17', '-O3', path, '-o', exe])
            for B in counts:
                limit = 125 - 18 - 2*B - (8-4)
                lines = check_output([exe, str(B), str(limit)], text=True).splitlines()
                want = [] if B < 3 else [f'H 97 0 {i} {29-2*i} {13+i} 0' for i in range(7, 14)]
                assert lines == want
                assert all(int(row.split()[-1]) == 0 for row in lines)
                print('B, clip limit, profiles, with k>=4', B, limit, len(lines), 0)


def independent(row):
    # At most three mutually nonadjacent contacts. Keep all actual unit blocks.
    k = len(row)
    pairs = list(combinations(range(k), 2))
    for intersections in product(range(7), repeat=len(pairs)):
        loss = sum(intersections)
        if loss >= 7 or sum(d for d,b in row)-loss > 25-k:
            continue
        singles = [[] for _ in row]
        partners = [[] for _ in row]
        for (i,j), h in zip(pairs, intersections):
            for v,w in ((i,j),(j,i)):
                partners[v].append((w,h))
                if h == 1:
                    singles[w].append(v)
        triple = k == 3 and min(intersections) > 0 and sum(d for d,b in row)-loss < 25-k
        choices = []
        for w,(_,b) in enumerate(row):
            limit = len(singles[w]) if triple and b else min(b,len(singles[w]))
            choices.append([s for i in range(limit+1) for s in combinations(singles[w],i)])
        for blocks in product(*choices):
            if any(i in blocks[j] and j in blocks[i] for i,j in pairs):
                continue
            yield 30*loss + sum(pay(d,tuple((*row[w],h,v in blocks[w]) for w,h in partners[v]))
                                for v,(d,b) in enumerate(row))


def prices():
    base = {8:30, 9:60, 10:60, 11:45, 12:-200}
    types = {(d,b): base[d]-Fraction(38*b,13-d) for d in base for b in range(d-7)}
    assert [coverage(d) for d in range(8,14)] == [52,63,75,84,96,113]
    for (d,b),p in types.items():
        assert 60*d-p >= 450
        for s in range(14-d):
            assert (13-d-s)*(60*d-p) + 660*(d-8) - 38*b + 450*s <= 690+30*coverage(d)
    assert 30*7 + 60 - 3*60 > 78
    for k in range(4):
        least, checked = 10**6, 0
        for row in combinations_with_replacement(types,k):
            net = 60-sum(types[t] for t in row)
            if k < 2:
                least = min(least,net)
                continue
            for charge in independent(row):
                least = min(least,net+charge)
                checked += 1
            for j in range(2,k+1):
                for part in combinations(row,j):
                    least = min(least,net+raw(k,j,sum(d for d,b in row),sum(d for d,b in part)))
        assert (checked,least) == [(0,60),(0,0),(985,0),(3202,78)][k]
        print('k, independent tests, price floor',k,checked,least)
    assert min(30*d-p for (d,b),p in types.items()) == 210
    assert 210*4-690 >= 78
    # Ordinary loss, allowing the largest price per degree, for the corollary.
    for k in (5,6):
        least = min(raw(k,j,sum(ds),sum(ds[:j]))+60-sum(base[d] for d in ds)
                    for ds in combinations_with_replacement(base,k) for j in range(k+1))
        assert least == {5:390,6:570}[k]
    assert 450*7-2190 == 960
    assert 450*6-2190+60*6 == 870
    assert 450*8-2190 == 1410
    special = 450*8 - 30*3*25 + 60 + 60*8
    assert special == 1890
    for B,e,upper in ((3,20,2838),(4,18,2914),(5,18,1670)):
        budget = 25*690+42*60+2*38*B-660*(e+2*B)
        lower = special + (14*78 if B <= 4 else 0)
        assert budget == upper < lower
        print('B, minimum e_C, budget, demand',B,e,budget,lower)
    four = min(960+3*390, 2*390+570+870)
    for t,demand in [(2,2*960), (3,2*570+870), (4,four)]:
        assert demand > 1670
        assert demand+78*(15-t) > 2914
        print('outside actives, minimum charge, with reservation',t,demand,demand+78*(15-t))


if __name__ == '__main__':
    prices()
    clipped()
