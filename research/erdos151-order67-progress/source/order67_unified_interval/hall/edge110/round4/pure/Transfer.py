"""Replay the population recursion, exact X prices and catalogue join. See README.md."""
from pathlib import Path
from hashlib import sha256
from collections import Counter
from io import StringIO
from tempfile import TemporaryDirectory
import csv
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Assertions required")
sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
root = here.parents[3]
active = root/'active_contacts/round3'
sys.path.insert(0, str(active))
import Prices
import Zero

keys = ('E','e','D','aa','u','m5','m6','m7')
support = [(1,0),(2,0),(0,0),(1,1),(2,1)]
refs = ['Zero.md', 'Six.md and README.md', 'Seven.md']
SRC = root/'hall/edge110/Survivors.csv'


def pinned(file, digest):
    data = file.read_bytes()
    assert sha256(data).hexdigest()==digest, file
    return data.decode()


def output(name, columns, rows):
    stream = StringIO()
    writer = csv.writer(stream, lineterminator='\n')
    writer.writerow(columns)
    writer.writerows(rows)
    data = stream.getvalue().encode()
    if sys.argv[1:] == ['--emit']:
        (here/name).write_bytes(data)
    else:
        assert sys.argv[1:] == [] and data == (here/name).read_bytes(), name


def population_tests(tmp):
    raw = pinned(active/'Weighted.cpp','cf14e6445c5e661d289512a62b7a220885e5e130a94f88e6db7dfa6d82a2ce85')
    src = pinned(root/'hall/edge110/Weights110.cpp','6d6acd9d8a159508acddd960bcc095b4259e739124aa0331288bd625c3ffbca2')
    for name,digest in [('Cross.py','da6430e1b50a572dce2e1083f08c2c118e9a388ce5164ea551acee8e5984e65c'),
                        ('Profiles.cpp','45ad82ea0be28c57109c1130a3bf9b8a6776643b3802e26ec369e20c17db791a')]:
        pinned(root/'hall/edge111/Saturation'/name,digest)
    pinned(active/'Prices.py','0476ad3a6e8bdb52882401bc7e22c6cbbe4bcf2699ec3106274d30a7c41e73d0')
    charges = pinned(active/'Prices.csv','1e58e2eeab066904056a0c0d8486cec61022ab729b5170715ea2bf7f6b0bc1db')
    rates = {}
    for row in list(csv.reader(StringIO(charges)))[1:]:
        B,*v = map(int,row)
        if v[5]==0:
            rates[B,tuple(v[:5])] = v[6:-1]

    def compiled(body, bs):
        exe = tmp/'populations'
        subprocess.run(['g++','-std=c++17','-O3','-x','c++','-','-o',exe],input=body,text=True,check=True)
        for B in bs:
            with (tmp/f'g{B}').open('w') as out:
                subprocess.run([exe,str(B),str(105-2*B)],stdout=out,check=True)

    # Print the neighbour rows also for B=2, using the original 18 at eight.
    assert raw.count('floorWeight[8]=B==2 ? 17 : 18;') == 1
    compiled(raw.replace('floorWeight[8]=B==2 ? 17 : 18;', 'floorWeight[8]=18;'), [0,1,2])
    tables = {b:list(Prices.profiles(tmp,b)) for b in range(3)}
    assert list(map(len,tables.values()))==[13,30,9]
    with (tmp/'g0').open() as zero:
        last = Zero.weighted(zero)
    for leaf in (1,2):
        count = Zero.check(leaf)
        assert count == [(45,32,0,0),(63,36,17,0)][leaf-1]
        print('B0 leaf edges, group counts, pair count, orientations',leaf,*count)
    compiled(src,[2])
    assert [(c,p) for c,p,r in Prices.profiles(tmp,2)] == [(c,p) for c,p,r in tables[2]]

    # One change only, justified by the tight-eight transfer in README.md.
    assert raw.count('!B && total>=10') == 1
    compiled(raw.replace('!B && total>=10','B<=1 && total>=10'),[1])
    smaller = {p:(c,r) for c,p,r in Prices.profiles(tmp,1)}
    assert len(smaller)==6 and set(smaller)<={p for c,p,r in tables[1]}
    print('B1 strict profiles through 103',len(smaller))
    pops, caps = [], {}
    for b,u in support:
        K = 105-2*b-u
        caps[b,u] = -1
        reasons = Counter()
        for c,p,rows in tables[b]:
            assert sum(p)==42 and c==sum(i*n for i,n in enumerate(p))
            if c>K or (c<K and not p[4]):
                continue
            assert K==c and p[4]<=1  # no hidden overflow above four
            n = sum(p[:3])
            # Integer certificate on the old rows, independently of new exclusions.
            items = list(Prices.histogram_rows(b,p,rows))
            upper = Prices.check(p,items,rates[b,p])
            caps[b,u] = max(caps[b,u],upper)
            if b==2:
                assert n>=23
                reason = 'seven-pairs'
            elif b==1:
                if p not in smaller:
                    reason = 'strict-eight'
                elif n>=21:
                    assert p[1]>0 and n-1-6>=14
                    reason = 'six-pairs'
                else:
                    assert p[1] and not p[4]
                    roots = [h for i,h in smaller[p][1] if i==1]
                    assert roots and all(sum(j*a for j,a in enumerate(h))<11+sum(h) for h in roots)
                    reason = 'diameter'
            else:
                reason = 'upper-21' if n>=21 else 'zero-nine' if p in last else 'diameter'
            pops.append([b,u,K,*p,n,upper,reason])
            reasons[reason]+=1
        assert reasons
        print('B u K profiles X_cap',b,u,K,sum(reasons.values()),caps[b,u],dict(sorted(reasons.items())))
    output('Populations.csv','aa u K k0 k1 k2 k3 k4 cheap price_cap exclusion'.split(),pops)
    return caps


def transfer(caps):
    data = pinned(SRC,'74538709d5a9c828febcf6b42c2ce9e9687df269c4a8739dbd08bac84a762b93')
    records = list(csv.DictReader(StringIO(data)))
    full, owned = set(),set()
    rows,priority = [],[]
    for row in records:
        key = tuple(int(row[k]) for k in keys)
        E,e,D,b,u,m5,m6,m7 = key
        assert E in (16,18,20) and e==20 and key not in full
        full.add(key)
        mask = int(row['Xmask'])
        assert mask and (mask&-mask).bit_length()-1==int(row['Xmin']) and mask.bit_length()-1==int(row['Xmax'])
        first = price = final = mask
        reason = 'untested'
        if b<=2:
            assert (b,u) in caps and D==e+u and m5==m6==m7==0
            owned.add((E,b,u))
            reason = refs[b]
            if E==20 and mask>>83&1:
                first &= ~(1<<83)
                priority.append([*key,mask,first,reason])
            price = first & ((1<<(caps[b,u]+1))-1)
            final = 0
        assert not (final & ~price or price & ~first or first & ~mask)
        rows.append([*key,mask,first,price,final,reason])
    assert owned=={(E,b,u) for E in (16,18,20) for b,u in support}
    assert len(priority)==2 and {(r[3],r[4]) for r in priority}=={(1,0),(2,0)}
    assert {k for k,r in zip([tuple(row[:8]) for row in rows],rows) if k[0]==20 and r[8]>>83&1}=={tuple(r[:8]) for r in priority}
    summary = []
    for i,stage in enumerate(('input','priority','price','final'),8):
        live = [r for r in rows if r[i]]
        entry = [stage,len(live),sum(r[i].bit_count() for r in live),
                 len({tuple(r[2:8]) for r in live}),len({(r[0],r[2]) for r in live})]
        print(*entry)
        summary.append(entry)
    assert summary[0][1:]==[588,16119,196,78]
    assert summary[1][1:]==[588,16117,196,78]
    assert summary[-1][1:]==[573,15453,191,78]
    output('Priority.csv',(*keys,'input_Xmask','retained_Xmask','certificate'),priority)
    output('Cuts.csv',(*keys,'input_Xmask','after_priority','after_price','retained_Xmask','certificate'),rows)
    output('Counts.csv','stage rows pairs tuples states'.split(),summary)


if __name__=='__main__':
    with TemporaryDirectory() as tmp:
        transfer(population_tests(Path(tmp)))
