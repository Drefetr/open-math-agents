"""Exact round-five join. No optimiser or external Python package needed."""
import csv
import gzip
import hashlib
import io
import sys
from collections import Counter, defaultdict
from contextlib import redirect_stdout
from pathlib import Path

import Family
import Signed
import Single

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
KEY = 'H a E D e j'
WINDOW = ((1 << 81) - (1 << 67))
if not __debug__ or Path.cwd() != ROOT:
    raise SystemExit('From order67_unified_interval run python3 -B active_contacts/round5/Check.py')


def check_inputs():
    for line in (HERE/'Inputs.sha256').read_text().splitlines():
        digest, name = line.split()
        assert hashlib.sha256(Path(name).read_bytes()).hexdigest() == digest, name
    sys.path.insert(0, str(ROOT))
    from active_contacts.deletion_rows import F12
    assert F12 == Single.F12
    Family.check_drop()


def read(name, fields):
    path = ROOT / 'integration' / name
    with (gzip.open if name.endswith('.gz') else open)(path,'rt',newline='') as stream:
        for row in csv.DictReader(stream):
            yield tuple(int(row[k]) for k in fields.split())


def save(name, text):
    # Compare uncompressed data to avoid a dependency on the local zlib version.
    path = HERE/name
    data = text.encode('ascii')
    zipped = name.endswith('.gz')
    if sys.argv[1:] == ['--write']:
        path.write_bytes(gzip.compress(data, compresslevel=6, mtime=0) if zipped else data)
    raw = path.read_bytes()
    assert (gzip.decompress(raw) if zipped else raw) == data, name
    print(name, len(text.splitlines())-1, 'rows')


def table(name, columns, rows):
    stream = io.StringIO()
    out = csv.writer(stream,lineterminator='\n')
    out.writerow(columns.split())
    out.writerows(rows)
    save(name,stream.getvalue())


def census(records):
    return (len(records),len({k[:4] for k in records}),len({k[:3] for k in records}))


def branches(H,a,E,D,e):
    """Outer projections of (marked cut, mixed high count), for gaps <=11."""
    r = 67-H-a
    assert 0 <= D-e <= 11 and 0 <= r <= 1
    if r == 0:
        yield 0,0
    for c in range(5, D-e+1):
        if r == 1 or c <= 7:
            yield c,1-r
        if c >= 9:
            yield c,2-r


def prove(k, X, prices):
    H,a,E,D,e,j = k
    assert 26 <= a <= 33
    if H+a < 67 and E < 44:
        assert X == 80 and E in (16,30) and D-e >= 12
        return []
    result = []
    for c,m in branches(*k[:5]):
        u = D-e-c
        h = -1
        if E >= 44:
            case = H,a,E,D,e,X,c,m
            margin, i = max((Family.margin(case,p),i) for i,p in enumerate(prices))
            result.append((*k,X,c,m,u,h,'family'+str(i),margin,Family.SCALE))
            continue
        assert H+a == 67 and E in (16,18,24)
        if c:
            assert m == 1 and Single.verifies_mixed(a,E,e,u,X,c)
            for h in range(6,14-c):
                result.append((*k,X,c,m,u,h,'mixed',Single.margin(a,e,u,X,c,h),a))
            continue
        if E == 24:
            assert X == 80 and a in (26,27)
        else:
            assert Single.verifies(a,E,e,u,X)
        partial = E == 24 and a == 27
        val = Single.margin(a,e,u,X,partial=partial)
        result.append((*k,X,c,m,u,h,'partial27' if partial else 'single',val,a-int(partial)))
    assert result and min(v[-2] for v in result) > 0
    return result


def join():
    prices = Family.prices()
    data = {tuple(k):(lo,hi,n<<67) for *k,lo,hi,n in
            read('round4/Reduced.csv.gz',KEY+' Xmin Xmax near')}
    assert census(data)==(35415,5939,365)
    masks25 = {tuple(k):m for *k,m in read('round4/Records25.csv',KEY+' retained') if m}
    for E,e,D,mask in read('round4/Exact42.csv','E e D Xmask'):
        masks25[42,25,E,D,e,1] = mask
    assert masks25.keys() == {k for k in data if k[1]==25}
    prior = defaultdict(list)
    final = defaultdict(list)
    left = {}
    cuts, ledger, full, survivor = [], [], [], []
    for k,(lo,hi,bits) in data.items():
        H,a,E,D,e,j = k
        assert lo >= 77 and hi >= lo and not bits & ~WINDOW
        assert lo == (bits&-bits).bit_length()-1 if bits else lo > 80
        assert not bits >> (hi+1)
        if hi <= 80:
            assert bits >> hi & 1
        after = bits
        why, ref = 'unchanged','-'
        if a == 25:
            mask = masks25[k]
            assert (mask & WINDOW, mask.bit_length()-1, (mask&-mask).bit_length()-1)==(bits,hi,lo)
            if E == 16:
                why,ref = 'witness25','critical_transfer/round4/README.md'
            elif H == 42 and (E,e) != (18,18):
                why,ref = 'endpoint42','path_boundary/Endpoint42.md'
            if why != 'unchanged':
                full.append((*k,mask,0,why,ref))
                after = 0
        for X in range(77,81):
            if not bits >> X & 1:
                continue
            prior[X].append(k)
            if a != 25:
                proof = prove(k,X,prices)
                if proof:
                    ledger.extend(proof)
                    after &= ~(1<<X)
                    why,ref = 'prices','Certificates.csv'
            if after >> X & 1:
                final[X].append(k)
                survivor.append((*k,X,67-H-a,'untested with D-e at least twelve'))
        assert 0 <= after and not after & ~bits
        cuts.append((*k,bits,after,why,ref))
        if why in ('witness25','endpoint42'):
            continue
        lower = (after&-after).bit_length()-1 if after else max(lo,81)
        if lower <= hi:
            left[k] = lower
    assert [census(prior[X]) for X in range(77,81)] == [
        (92,35,15),(176,61,18),(502,173,27),(844,291,42)]
    assert len(final[77])+len(final[78])+len(final[79]) == 0
    for X in range(77,81):
        print(X,census(prior[X]),'to',census(final[X]))
    print('Charged cases',Counter(v[-3] for v in ledger))
    print('Full removals',Counter(v[-2] for v in full),sum(row[6].bit_count() for row in full),'full bits')
    print('Remaining records, states, groups',census(left))
    print('Residual at 80',Counter((k[0],k[1],k[2]) for k in final[80]))
    print('H floors',{H:min(left[k] for k in left if k[0]==H) for H in range(34,43)})
    print('Support floors',{a:min(left[k] for k in left if k[1]==a) for a in range(25,34)})
    labels = KEY+' input_Xmask retained_Xmask reason certificate'
    table('Cuts.csv.gz',labels,cuts)
    table('Full25.csv',labels,full)
    table('Certificates.csv',KEY+' X c m u mixed_bare price numerator denominator',ledger)
    table('Residual80.csv',KEY+' X r status',survivor)
    return prior[77]


def signed():
    stream = io.StringIO()
    with redirect_stdout(stream):
        Signed.main(HERE/'Cuts.csv.gz')
    save('Signed.csv.gz',stream.getvalue())


if __name__ == '__main__':
    assert sys.argv[1:] in ([], ['--write'])
    check_inputs()
    keys = join()
    import Profiles
    Profiles.generate(keys, branches, table, read, KEY)
    import Sample
    Sample.verify(read,KEY)
    signed()
    import Wide
    old, current = Wide.full(read,table)
    assert Wide.stats(current) == (32382,5555,344,389366)
    Wide.signed(old,current,table)
