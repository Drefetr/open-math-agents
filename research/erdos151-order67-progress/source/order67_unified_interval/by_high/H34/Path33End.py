"""After Path33 the only possible Trial triple is (e,c,D) = (22,0,22)."""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[1] / 'inactive_recurrence/round5'
sys.path.insert(0, str(SOURCE))
import Refine
from Verify import verify


def check():
    trial = json.loads(gzip.decompress((SOURCE/'Trial.json.gz').read_bytes()))
    live = {(tuple(k), x) for k, _, mask in trial
            for x in range(mask.bit_length()) if mask >> x & 1}
    assert len(live) == 140
    # Every witness spans by a=33, E<=22. Path33 forces E>=22.
    key = (22, 0, 22)
    assert all(k[0] in (18, 20) or k == key for k, x in live)
    rest = {x for k, x in live if k == key}
    assert rest == set(range(83, 98))
    data = json.loads(gzip.decompress((HERE/'Path33End.json.gz').read_bytes()))
    for lo, hi, seq in data:
        assert lo <= hi
        for x in range(lo, hi+1):
            rest.remove(x)
        # Use the largest width cap and smallest X together.
        m, _, base = Refine.config(key, lo)
        U, B = 1184+2*hi, 27
        for target, p in seq:
            mat = Refine.setup(m, U, B, base)
            labels, neq = mat[2:]
            assert labels.index('x') < neq and p[labels.index('x')] <= 0
            assert p[labels.index('inc')] == 0
            assert target in ('width', 'B')
            bound = verify(mat, p, target)
            if target == 'width':
                assert bound < U
                U = bound//2*2
            else:
                assert bound < 2*B
                B = bound//2
        assert B < 0
        print("Path33 end", lo, hi, len(seq), "upper B", B)
    assert not rest


if __name__ == '__main__':
    check()
