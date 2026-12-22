"""Replay Small.md. All profiles give necessary conditions. No exterior high-degree tests."""
from argparse import ArgumentParser
from collections import Counter
from csv import writer
from hashlib import sha256
from io import StringIO
from pathlib import Path
from runpy import run_path
from subprocess import run
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Assertions required")

here = Path(__file__).resolve().parent
root = here.parents[3]
pure = root/'hall/edge110/round4/pure'
saturation = root/'hall/edge111/Saturation'
active = root/'active_contacts/round3'


def pin(path, digest):
    data = path.read_bytes()
    assert sha256(data).hexdigest() == digest, path
    return data.decode()


def sources():
    for name, digest in [
        ('Zero.py', 'aa12b8d80887915720150b559aabe9ebb813d5850cdb4509c6e152c06ecef498'),
        ('Six.cpp', '7dfe66e1be2aeccd449d43be029c83a726fac897cdfd6a458b9c813d6d85a34f'),
        ('Small.cpp', '78615bfb73ef19dd25b954f8b2448e2be3ffcc01c5930ca98705c964e2a47d42'),
        ('Small.txt', '0683f84ad21fffbecceaecdcaf965d001a4e4414ca7149fcb7fe9eb8314432b2'),
        ('SevenPair.cpp', 'a0f01559150efa51cdb9a80923f496aa26589357c6e66a512e2bdce1bd786200'),
        ('Census.hpp', '7198a6a2027b1556554527c2789c58484c6fd2d0521621165df43431470340d8'),
        ('census.cpp', 'e6c119d4542cfa69b7e5e8bf0d7456936dae8e277a9e9710d8e796036cc3f736'),
        ('Replay.py', '66b0c2de00d398202527d729b8e91ed20fcf7c1d60bbd22b395564b6a3c9357e')]:
        pin(pure/name, digest)
    pin(root/'pure_neighbourhoods/five/Caps.cpp', 'd6adc610baa84a6f8d31900a5b094c8b2a08efdb2841b6d08f9b6d99a9fcedf2')
    pin(saturation/'Cross.py', 'da6430e1b50a572dce2e1083f08c2c118e9a388ce5164ea551acee8e5984e65c')
    pin(saturation/'Profiles.cpp', '45ad82ea0be28c57109c1130a3bf9b8a6776643b3802e26ec369e20c17db791a')
    return pin(active/'Weighted.cpp', 'cf14e6445c5e661d289512a62b7a220885e5e130a94f88e6db7dfa6d82a2ce85')


def weight(row):
    return sum(i*n for i, n in enumerate(row))


def tables(tmp, src, cases):
    exe = tmp/'weighted'
    run(['g++', '-std=c++17', '-O3', '-x', 'c++', '-', '-o', exe],
        input=src, text=True, check=True)
    for b in cases:
        limit = 105 - 2*b
        text = run([exe, str(b), str(limit)], text=True, capture_output=True, check=True).stdout
        # Collect every weight-one row printed before top-level partner tests.
        rows = {}
        for line in text.splitlines():
            key, *vals = line.split()
            h = tuple(map(int, vals))
            if key == 'H':
                c, p = h[0], h[1:]
                assert len(p) == 5 and sum(p) == 42 and weight(p) == c <= limit
                assert p[4] <= 1 and (c == limit or not p[4])
                # Consequently the clipped and true costs agree even for u > 0.
                assert p not in rows
                rows[p] = set()
            elif key == '1':
                assert len(h) == 4 and p[1] > 0
                for v in range(p[4]+1):
                    rows[p].add((*h, v))
        assert all(bool(r) == bool(p[1]) for p, r in rows.items())
        yield rows


def classify(tmp):
    raw = sources()
    assert raw.count('floorWeight[8]=B==2 ? 17 : 18;') == 1
    src = raw.replace('floorWeight[8]=B==2 ? 17 : 18;', 'floorWeight[8]=18;')
    base = list(tables(tmp, src, range(3)))
    assert list(map(len, base)) == [13, 30, 9]
    assert src.count('!B && total>=10') == 1
    strict, = tables(tmp, src.replace('!B && total>=10', 'B<=1 && total>=10'), [1])
    assert len(strict) == 6 and strict.keys() <= base[1].keys()
    assert {p: r for p, r in base[0].items() if weight(p) == 104} == {
        (0, 0, 22, 20, 0): set(),
        (0, 6, 10, 26, 0): {(0, 3, 2, 0, 0)}}

    output = []
    nine = {}
    for b, table in enumerate(base):
        for p in sorted(table, key=lambda p: (-weight(p), p)):
            k = weight(p)
            u = 105 - 2*b - k
            cheap = sum(p[:3])
            if b == 2:
                assert cheap >= 23
                reason = 'seven-pairs'
            elif b == 1 and p not in strict:
                reason = 'strict-eight'
            elif cheap >= 21:
                if b:
                    assert p[1] and cheap-1-6 >= 14
                reason = 'six-pairs' if b else 'upper-21'
            else:
                assert p[1] > 0
                roots = strict[p] if b else table[p]
                survivors = {h for h in roots if weight(h) >= 11 + sum(h)}
                if survivors:
                    assert not b
                    nine[p] = survivors
                reason = 'zero-nine' if survivors else 'diameter'
            output.append((b, u, k, *p, cheap, reason))
    assert nine == {(0, 1, 19, 22, 0): {(0, 0, 6, 3, 0)},
                    (0, 2, 17, 23, 0): {(0, 1, 4, 4, 0)}}
    for rows in nine.values():
        for h in rows:
            assert sum(h) == 9 and weight(h) == 21 and h[3] >= 3
    check = run_path(str(pure/'Zero.py'))['check']
    assert [check(1), check(2)] == [(45, 32, 0, 0), (63, 36, 17, 0)]
    counts = Counter(row[:2] for row in output)
    assert counts == {(0, 0): 11, (0, 1): 2, (1, 0): 21,
                      (1, 1): 9, (2, 0): 6, (2, 1): 3}
    print('Excluded by (B,u)', dict(counts))
    return output


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--pairs', type=int, metavar='JOBS',
                        help='also repeat the historical pair searches')
    parser.add_argument('--emit', action='store_true', help='regenerate Small.csv')
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        rows = classify(tmp)
        if args.pairs is not None:
            assert 1 <= args.pairs <= 357102
            run_path(str(pure/'Replay.py'))['check'](tmp, args.pairs)

    stream = StringIO()
    out = writer(stream, lineterminator='\n')
    out.writerow('B u K k0 k1 k2 k3 k4 cheap exclusion'.split())
    out.writerows(rows)
    path = here/'Small.csv'
    data = stream.getvalue().encode()
    if args.emit:
        path.write_bytes(data)
    else:
        assert path.read_bytes() == data
    print('Small.csv', len(rows), 'populations, no survivors')


if __name__ == '__main__':
    main()
