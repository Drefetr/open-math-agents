"""Run both passes of the inherited, integer-only weighted recursion."""
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def compute():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    data = (HERE.parents[1] / 'Weights110.cpp').read_bytes()
    assert sha256(data).hexdigest() == '6d6acd9d8a159508acddd960bcc095b4259e739124aa0331288bd625c3ffbca2'
    src = data.decode()
    old = 'if (!B && total>=10 && tw==3*total-6) return false;'
    new = 'if (total>=10 && tw==3*total-7 && h[3]>=total-6) return false;'
    assert src.count(old) == 1
    src = src.replace(old, new)
    src = src[:src.index(' B=atoi(argv[1]);')] + '''
 B=3;
 floorWeight[5]=atoi(argv[1]);
 assert(floorWeight[5]==5 || floorWeight[5]==6);
 floorWeight[6]=11;
 floorWeight[7]=14;
 floorWeight[8]=17;
''' + src[src.index(' prepare();'):]
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp)/'weights.cpp'
        path.write_text(src)
        run = Path(temp)/'weights'
        subprocess.run(['g++', '-O3', '-std=c++17', path, '-o', run], check=True)
        result = []
        for w in ('5', '6'):
            lines = subprocess.check_output([run, w, '99'], text=True).splitlines()
            rows = [tuple(map(int, s.split()[1:])) for s in lines]
            # Each pass has its own empty memo. For the second pass use Five.md.
            assert rows == [(99, 0, z, 27-2*z, 15+z, 0)
                            for z in ([0, 7, 8, 9, 10] if w == '5' else [0])]
            result.append(rows)
    return result


if __name__ == '__main__':
    for t, rows in enumerate(compute(), start=5):
        for row in rows:
            print(t, 11, 14, 17, *row)
