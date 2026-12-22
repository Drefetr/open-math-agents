"""Projection onto eleven positions, and the exceptional tripartite test."""
import sys
from itertools import combinations


def padded():
    counts = [0] * 31
    with open('../order67_exclude45/residual11_exc.txt') as source:
        for line in source:
            bits = int(line.split()[1])
            assert 0 <= bits < 1 << 55
            rows = [0] * 12
            for i in range(11):
                for j in range(i):
                    if bits >> (i*(i-1)//2+j) & 1:
                        rows[i] |= 1 << j
                        rows[j] |= 1 << i
            e = bits.bit_count()
            if e <= 30 and max(r.bit_count() for r in rows) <= 6:
                counts[e] += 1
                print(e, *rows)
    print('Padded by edge count', [(i,n) for i,n in enumerate(counts) if n], file=sys.stderr)
    assert sum(counts) == 137


def check():
    for line in sys.stdin:
        e, *rows = map(int, line.split())
        assert len(rows) == 12 and sum(m.bit_count() for m in rows) == 2*e
        assert any(
            ((rows[i] & rows[j] & rows[k]) & N).bit_count() >= 3
            for a,b,c in combinations(range(12), 3)
            for N in [rows[a] & rows[b] & rows[c]]
            for i,j,k in combinations([q for q in range(12) if N >> q & 1], 3)
        )
        print(e, 'contains K3,3,3')


if __name__ == '__main__':
    assert sys.argv[1:] in (['--padded'], ['--check'])
    if sys.argv[1] == '--padded':
        padded()
    else:
        check()
