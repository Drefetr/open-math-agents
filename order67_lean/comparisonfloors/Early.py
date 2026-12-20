"""Exact sensitivity of the retained H=26..29 prices to the three overlap inputs.

Run with Python -B. Uses g++ with assertions, the original noncolourable
pricing code and a private copy of LiveDeletion.cpp in a temporary directory.
"""
import csv
import hashlib
import io
import itertools
import json
import re
import subprocess
import sys
import tempfile
from contextlib import redirect_stdout
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable assertions")
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LOW = ROOT / 'order67_lower'
sys.path.insert(0, str(LOW))
import Order67Lower as B
import Order67Small29 as S
import Order67LowerFloors as F

CODES = [''.join(map(str, k)) for k in itertools.product(range(2), range(2), range(3))]
FLAGS = {1: ['WEIGHTED'], 2: ['NINE'], 3: ['NINE', 'WEIGHTED'],
         4: ['NINE', 'WEIGHTED', 'STRICTCUT']}
SOURCES = [ROOT / f'Order67G11{name}.py' for name in
           ('Verify', 'NineteenVerify', 'TwentyFourVerify', 'TwentyFiveVerify', 'CoreEight', 'CoreExcess')]
SOURCES += [LOW / s for s in ('Order67Lower.py', 'Order67LowerFloors.py', 'Order67Small29.py',
                               'LiveDeletion.cpp', 'NineLoss.py', 'verification/complete.log')]
SOURCES += sorted(p for p in (LOW / 'prices').glob('*.json') if 'colour' not in p.name)


def floors(code):
    x, y, z = map(int, code)
    t = F.propagate({(10, 37): 100+x, (10, 38): 109+y, (10, 39): 117+z,
                     (11, 47): 168, (12, 51): 178, (12, 58): 261})
    if code == '112':
        assert t == S.T
    if code == '000':
        assert t == F.improved()
    return t


def terminals(t, mode):
    # Recompute both the scalar and weighted choices, including integer ceilings.
    out = []
    for j in range(13):
        n = 67-j
        a = [i*i + t[12][n-1-i] for i in range(14)]
        scalar = max(-((-n*min(v-q*i for i, v in enumerate(a)))//(n-2*q))
                     for q in range((n+1)//2))
        assert scalar == t[13][n]
        if not j:
            continue
        if mode not in (1, 3, 4):
            out.append(1336-52*j-4*scalar)
            continue
        h = [58*i-r for i, r in enumerate([0]*10+[6, 16, 30, 44])]
        f = [2*v-n*i for i, v in enumerate(a)]
        best = 0
        for i, l in itertools.combinations(range(14), 2):
            p, q = h[l]-h[i], f[i]-f[l]
            if p < 0 or q <= 0:
                continue
            k = min(q*v+p*w for v, w in zip(h, f))
            best = max(best, -((-k*n)//q))
        assert best > 0
        out.append(29*(1336-52*j)-best)
    return tuple(out)


def array(values):
    return '{' + ','.join(map(str, values)) + '}'


def replace(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


def generate(td, t, mode, *, transfer=False):
    # ULTRA is a table switch. The stale scalar T array and the residual R
    # must BOTH be replaced for a weaker run. Check the exact terminal rows.
    cpp = (LOW/'LiveDeletion.cpp').read_text()
    cpp = replace(cpp, '{338,324,310,296,282,270,256,243,231,219,208,195,185}',
                  array(t[13][67-j] for j in range(13)))
    cpp = replace(cpp, '{178,190,201,213,225,237,250,261}',
                  array(t[12][n] for n in range(51, 59)))
    assert all(t[12][n] == F.PUBLISHED_12[n] for n in range(41, 67) if n not in range(51, 59))
    cpp = replace(cpp, '  tables();', '  tables();\n  int check[]=' + array(terminals(t, mode)) +
                  '; for (int j=1;j<=JMAX;j++) assert(terminalLoss[j]==check[j-1]);')
    if transfer:
        # Conditional alternative only. Restrict each state and successor,
        # not merely the initial filtering of the price columns.
        assert mode == 4
        cpp = replace(cpp, 'e>=8&&e%2==0&&e<=d&&48*e>=14*t', 'e>=14&&e%2==0&&e<=d&&2*e>t')
        cpp = replace(cpp, 'for(int t=21;', 'for(int t=24;')
        assert cpp.count('t-21') == 2
        cpp = cpp.replace('t-21','t-24')
    src, exe = td/'trial.cpp', td/'trial'
    src.write_text(cpp)
    subprocess.run(['g++', '-std=c++17', '-O3', '-DULTRA', *['-D'+s for s in FLAGS[mode]],
                    str(src), '-o', str(exe)], check=True)
    raw = subprocess.check_output([str(exe)])
    lines = raw.splitlines()
    if transfer:
        assert hashlib.sha256(raw).hexdigest() == 'd9520320837b0a0278975219a550743e58d7fd7da4a4f4018001f91bdadd9d11'
    assert lines[0] == b't,E,D,loss' and len(lines) == (158388 if transfer else 194349)
    return [r for line in lines[1:] if (r := tuple(map(int, line.split(b','))))[1] % 2 == 0]


def pricing(mode, tab, t):
    # The Small29 initializer constructs and immediately discards unweighted
    # columns. Keep exactly the non-cut columns and use the intended table.
    B.losses = lambda _: tab
    S.table = lambda _: tab
    S.T = t
    for h in range(26, 30):
        for label, kw in B.cases(h):
            if kw['kind'] == 'colour':
                continue
            ch = 0 if kw['kind'] == 'excess' or h <= 27 else h-27
            if mode == ch:
                yield f'{h}_{label}', B.System(h, **kw)
    for label, args in S.cases.items():
        if mode != (4 if label == 'E' else 3):
            continue
        m = S.system(*args)
        if args[4:5] == ('sum',):
            for v, _, c in m.cols:
                if v[0] != 'vertex':
                    continue
                _, d, b, _, _, _, r, _ = v
                if d == b >= 10 and not r:
                    n = 66-b
                    # For variants with a gap of 13, the original 32 is
                    # insufficient. Preserve any existing slack if the gap is 11.
                    c['sum'] += max(0, 4*(t[12][n]-t[12][n-1])-48)
                    assert 4*t[12][n] - max(32, 4*(t[12][n]-t[12][n-1])-16) <= 4*t[12][n-1]+16
        yield '29_small_'+label, m


def verify(name, m):
    prices = json.loads((LOW/'prices'/(name+'.json')).read_text())
    log = io.StringIO()
    with redirect_stdout(log):
        bound = m.verify(prices, strict=False)
    gap, rounding = map(int, re.search(r'gap (-?\d+) rounding (\d+) upper ', log.getvalue()).groups())
    assert gap + rounding == bound
    return name, 1, len(m.cols), bound, gap, rounding


def inputs():
    base = F.propagate({(11, 47): 168})
    top = floors('112')
    for mode, t in [(0, base)] + [(i, top) for i in range(1, 5)]:
        tag = 'T56' if not mode else 'ULTRA'
        for j in range(13):
            n = 67-j
            use = 'scalar-terminal' if j and mode in (0, 2) else 'scalar-self-check'
            yield 13, n, t[13][n], 'LiveDeletion.cpp/'+tag, use, 'conditional', mode, j
            for d in range(14):
                if mode == 0 and j in (1, 2, 3):
                    role = 'scalar+weighted'
                elif mode in (1, 3, 4) and j:
                    role = 'weighted+scalar-self-check'
                else:
                    role = 'scalar' if j and mode in (0, 2) else 'scalar-self-check'
                yield 12, n-1-d, t[12][n-1-d], 'LiveDeletion.cpp/'+tag, role, 'conditional', mode, j
    for n in range(52, 57):
        role = 'difference' if n == 52 else 'pure+previous-difference' if n < 56 else 'pure'
        yield 12, n, top[12][n], 'Order67Small29.py/sum', role, 'conditional', 3, ''


def write(name, header, data):
    dest = HERE/name
    buf = io.StringIO()
    writer = csv.writer(buf, lineterminator='\n')
    writer.writerow(header.split())
    writer.writerows(data)
    check(dest, buf.getvalue())


def check(path, content):
    if sys.argv[1:] == ['--write']:
        path.write_bytes(content.encode())
    else:
        assert not sys.argv[1:], 'Pass --write to regenerate'
        assert path.read_bytes() == content.encode(), path


def priced_inputs():
    # Price names mark a possible dependency by the j <= floor(e/8)
    # bound. This does not assert existence of a graph attaining that j.
    by_mode = {m: {} for m in range(5)}
    for h in range(26, 30):
        for name, kw in B.cases(h):
            if kw['kind'] == 'slice':
                by_mode[max(0, h-27)][f'{h}_{name}'] = kw['hi']
    for name, args in S.cases.items():
        by_mode[4 if name == 'E' else 3]['29_small_'+name] = args[1]
    for row in inputs():
        *_, role, _, mode, j = row
        if j == '':
            names = ['29_small_'+k for k in 'ABC']
        else:
            names = [name for name, hi in by_mode[mode].items()
                     if j and j*8 <= hi and role != 'scalar-self-check']
        yield (*row, '|'.join(names))


def main():
    check(HERE/'Early.sha256', ''.join(f'{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT)}\n'
                                       for p in SOURCES))
    write('EarlyInputs.csv', 'cap order bound source consumer status mode j price_domains', priced_inputs())
    tables = {k: floors(k) for k in CODES}
    low = F.propagate({(11, 47): 168})
    original = B.losses
    results = {code: [] for code in CODES}
    with tempfile.TemporaryDirectory() as tmp:
        for mode in range(5):
            base_tab = original(mode)
            original.cache_clear()
            groups = {}
            for v in CODES[::-1]:
                t = tables[v] if mode else low
                # Exact equality on the full DP input vector is enough to
                # reuse a table. Pure rows still use the variant's own floors.
                key = terminals(t, mode)
                groups.setdefault(key, []).append(v)
            for sig, codes in groups.items():
                print('mode', mode, *codes, flush=True)
                tab = base_tab if '112' in codes else generate(Path(tmp), tables[codes[0]], mode)
                if tab is not base_tab:
                    assert len(tab) == len(base_tab) and all(
                        a[:3] == b[:3] and a[3] >= b[3] for a, b in zip(tab, base_tab))
                for code in codes:
                    if mode == 0 and code != '112':
                        results[code].extend(results['112'])
                        continue
                    for name, m in pricing(mode, tab, tables[code]):
                        results[code].append(verify(name, m))
                        del m
                del tab
            del base_tab
    log = (LOW/'verification'/'complete.log').read_text()
    for name, _, cols, corrected, gap, rounding in results['112']:
        pat = rf'^{name}\.json {cols} columns \d+ prices gap {gap} rounding {rounding} upper {corrected}$'
        assert re.search(pat, log, flags=re.M) and corrected < 0
    for code, rows in results.items():
        assert len(rows) == 30 and sum(r[2] for r in rows) == 1180098
        assert {r[0] for r in rows} == {p.stem for p in SOURCES if p.suffix == '.json'}
        print(code, 'failed', *(r[0] for r in rows if r[3] >= 0))
    write('Early.csv', 'variant consumer shortcut columns corrected gap rounding',
          ((code, *r) for code in CODES for r in results[code]))


if __name__ == '__main__':
    main()
