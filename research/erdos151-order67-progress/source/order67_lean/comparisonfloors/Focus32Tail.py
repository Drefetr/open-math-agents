"""Conditional check of the historical H=32 tail price after the H=31 transfer."""
from pathlib import Path
import tempfile
from hashlib import sha256

from Focus31Tail import BOOST, HERE, ROOT, S, V, read, table, write


def main():
    for name in ['Early.sha256', 'EarlyReplacement.sha256']:
        for line in (HERE/name).read_text().splitlines():
            digest, path = line.split('  ')
            if path.endswith(('.py', '.cpp')):
                assert sha256((ROOT/path).read_bytes()).hexdigest() == digest
    prices = read(ROOT/'order67_lower33'/'UpperPrices.json',
                  'bb8a31a75cc90fa3890628f21209facef5f847221c93eaa7a44008e37260af55')
    full = V.B.System(32, 'excess')
    full.target = 104
    assert full.verify(prices['full']) < 0
    del full
    with tempfile.TemporaryDirectory() as folder:
        rows = table(Path(folder))
    V.deletion_table = lambda: rows
    S.T = BOOST
    V.CASES = {**V.CASES, 32: []}
    m = V.system(32, 48, 102, 27, 35)
    assert m.target == 87*1336 and 'allHigh' not in m.keys
    assert m.verify(prices['tail']) < 0
    assert {v[1:4] for v, _, _ in m.cols if v[0] == 'cut'} == {
        (n, e, d) for n in range(27, 36) for e in range(48, 103, 2) for d in range(e, 5*n+1)}
    write('Focus32TailInputs.csv', 'cap order bound source consumer status j',
          [(12, n, BOOST[12][n], 'LiveDeletion.cpp', 'H32/48-102', 'conditional', j)
           for j in range(1, 2+(102-18)//8) for n in range(53-j, 67-j)])


if __name__ == '__main__':
    main()
