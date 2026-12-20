"""Remaining conditional original H=31 checks, from e = 26 through 102."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

from Early import HERE, ROOT, LOW, array, replace, terminals, write
from EarlyReplacement import A
from Focus31 import BOOST, V, S, keys


def table(folder):
    cpp = (LOW/'LiveDeletion.cpp').read_text()
    cpp = replace(cpp, '{338,324,310,296,282,270,256,243,231,219,208,195,185}',
                  array(BOOST[13][67-j] for j in range(13)))
    cpp = replace(cpp, '{178,190,201,213,225,237,250,261};for(int i=0;i<8;i++)row[10+i]=R[i];',
                  array(BOOST[12][n] for n in range(41, 67))+';for(int i=0;i<26;i++)row[i]=R[i];')
    cpp = replace(cpp, '  tables();', '  tables();\n  int check[]='+array(terminals(BOOST, 4))+
                  '; for (int j=1;j<=JMAX;j++) assert(terminalLoss[j]==check[j-1]);')
    # Every surviving witness is an original witness. See Focus31.md for
    # the separate argument for the current union and its induced excess.
    cpp = replace(cpp, 'e>=8&&e%2==0&&e<=d&&48*e>=14*t', 'e>=18&&e%2==0&&e<=d&&2*e>t')
    cpp = replace(cpp, 'for(int t=21;', 'for(int t=27;')
    cpp = replace(cpp, 'TMAX=41', 'TMAX=36')
    assert cpp.count('t-21') == 2
    cpp = cpp.replace('t-21', 't-27')
    src, exe = folder/'tail.cpp', folder/'tail'
    src.write_text(cpp)
    subprocess.run(['g++', '-std=c++17', '-O3', '-DULTRA', '-DNINE', '-DWEIGHTED',
                    '-DSTRICTCUT', str(src), '-o', str(exe)], check=True)
    raw = subprocess.check_output([str(exe)])
    assert sha256(raw).hexdigest() == '8d55869a8266301fa9289663e8c2a56905181fa9d65d05c774fe35ba5131dd96'
    return [r for line in raw.splitlines()[1:] if (r := tuple(map(int, line.split(b','))))[1] % 2 == 0]


def model(lo, hi, used):
    m = V.system(31, lo, hi, 27, 36)
    t = BOOST[12]
    tag = f'{lo}-{hi}'
    for j in range(1, 2+(hi-18)//8):
        for n in range(53-j, 67-j):
            used.add((12, n, t[n], 'LiveDeletion.cpp', tag, 'conditional', j))
    if lo == 48:
        return m
    for v, _, c in m.cols:
        if lo >= 30:
            # These historical high-root rows have zero price.
            c.pop('allHigh', None)
        if v[0] == 'vertex':
            _, d, b, y, k, f, r, a = v
            h = d-b
            width = (31-2*y)*(d+b)+2*(13-d)*(h-a)
            avg = 6*width+(31-y)*(5-b)*f+y*r
            if b >= 6:
                e = hi-(0, 8, 14, 16)[min(r+a, 3)]
                if lo < 30:
                    for z in range(1+max(0, 1+(e-14)//8)):
                        n = 66-d-z
                        used.add((12, n, t[n], 'AllHigh.py', tag, 'conditional', ''))
                if hi <= 40:
                    avgmax = 0 if e < 18 else 1 if e < 26 else 2
                    link = min(2*(h*h//4), h*k)
                    args = [66-d-i for i in range(avgmax+1)]
                    for n in args:
                        used.add((12, n, t[n], 'Focus31Tail.py/average', tag, 'conditional', ''))
                    avg += 6*link-min(24*t[n]+96*i+128*(i > 0) for i, n in enumerate(args))
            if hi <= 40:
                c['average'] = avg
            p = b, y, f, int(d == b)
            g = h-a if f else a
            c['cent'] = int(g >= 2)*g-f*g
            if f:
                c['recv', p] = -20-g
                c['rece', p] = -20
        if v[0] == 'mark':
            _, x, y = v
            if hi <= 40:
                c['average'] = sum(-12*(13+q[0])+q[0]-q[1]-(5-q[0])*q[2]
                                   for p, q in ((x, y), (y, x)) if p[0] >= 6)
            for p, q in ((x, y), (y, x)):
                if p[2]:
                    c['recv', p] += 12-q[0]
                    if q[2]:
                        c['rece', p] += 12-q[0]
        if v[0] == 'unit':
            _, p, q = v
            if p[2]:
                c['recv', p] = -1
                if q[2]:
                    c['rece', p] = -1
    return keys(m)


def read(path, digest):
    raw = path.read_bytes()
    assert sha256(raw).hexdigest() == digest
    return json.loads(gzip.decompress(raw) if path.suffix == '.gz' else raw)


def main():
    for name in ['Early.sha256', 'EarlyReplacement.sha256']:
        for line in (HERE/name).read_text().splitlines():
            digest, path = line.split('  ')
            if path.endswith(('.py', '.cpp')):
                assert sha256((ROOT/path).read_bytes()).hexdigest() == digest
    full = V.B.System(31, 'excess')
    assert full.target == 103
    assert full.verify(read(A/'prices'/'H31full.json',
                            '92283042e86f117dae7108c195b617094abb012e8915fcad264a9cbf57167c01')) < 0
    del full
    prices = read(HERE/'Focus31Tail.json.gz',
                  '8544ac943e85d2ee0e88f968f6576be609589d084b6b4427b868ecc74b5b6a5d')
    prices['48-102'] = read(A/'prices'/'H31e48.json',
                            'd70a86be60a73c805824de72da36c0edfae595e7ed8dda249587fc856f269846')
    with tempfile.TemporaryDirectory() as folder:
        rows = table(Path(folder))
    V.deletion_table = lambda: rows
    S.T = BOOST
    covered, used = set(), set()
    for name, p in prices.items():
        lo, hi = map(int, name.split('-'))
        m = model(lo, hi, used)
        assert m.target == 87*1336
        print(name, end=' ', flush=True)
        assert m.verify(p) < 0
        covered.update(v[1:4] for v, _, _ in m.cols if v[0] == 'cut')
        del m
    assert covered == {(n, e, d) for n in range(27, 37)
                       for e in range(26, 103, 2) for d in range(e, 5*n+1)}
    print(len(covered), 'distinct (T,e,D) triples')
    write('Focus31TailInputs.csv', 'cap order bound source consumer status j', sorted(used))


if __name__ == '__main__':
    main()
