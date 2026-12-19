"""Replay archived projection filters and check exact accounting. Python 3.11+, Git."""
import csv
import gzip
import hashlib
import io
from collections import Counter
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
BASE = '5e293561975f2316af44f4aab2c2822dc96a08ac'
TIP = '1a9cb153674c52b2dcffd1f548fa3be8e15a7915'
BUNDLE = '40f4d4383b309541c848a2dc6fa685e81a624d9d88e6b16fd5b5a3ccf8b0ff6b'
PIN = '306697cf17ff448cacfc17aded7ed00839643169dd35890c640f5e6d0bcdb0d6'
HEADER = 'H,a,E,D,e,j,Xmask,Xmin,Xmax,near'.split(',')
SIZES = [(19671,224415),(19500,220328),(18728,207059),(18141,197626),
         (17622,188834),(15549,161365),(10001,92057),(9797,89903),(9792,89777)]
SLICES = [(579,3140),(1687,9422),(2768,20804),(2993,31072),(1707,24439),(58,900)]


def require(condition, context):
    if not condition:
        raise ValueError(context)


def git(folder, *args):
    return subprocess.check_output(['git', '-C', folder, *args])


def archive(tmp):
    """Unpack into a temporary object store. Leave the user's refs and index alone."""
    path = HERE/'Round17.bundle'
    require(hashlib.sha256(path.read_bytes()).hexdigest() == BUNDLE, 'bundle hash')
    db = tmp/'archive.git'
    git(tmp, 'init', '-q', '--bare', str(db))
    objects = git(ROOT, 'rev-parse', '--path-format=absolute', '--git-path', 'objects')
    (db/'objects/info/alternates').write_bytes(objects)
    git(db, 'update-ref', 'refs/heads/base', BASE)
    git(db, 'bundle', 'unbundle', str(path))
    def get(rel):
        return git(db, 'show', f'{TIP}:order67_unified_interval/{rel}')
    return get


def ledger(get):
    nodes = {}
    kinds = Counter()
    with (HERE/'Dependencies.tsv').open() as f:
        for row in csv.DictReader(f,delimiter='\t'):
            ident,kind,path = row['id'],row['evidence'],row['source']
            deps = [] if row['requires']=='-' else row['requires'].split(',')
            require(ident and ident not in nodes and set(deps)<=nodes.keys(),row)
            require(row['conclusion'] and kind in {
                'archived','Lean-source','external','adapter','written','import','accounting'},row)
            if kind=='archived':
                require(get(path),path)
            elif path.startswith('order67_unified_interval/manuscript/'):
                require((ROOT.parent/path).is_file(),path)
            else:
                require(git(ROOT,'show','ccec556ccccc8a97c5959b612277de6b773c6dda:'+path),path)
            nodes[ident] = {ident}.union(*(nodes[d] for d in deps))
            kinds[kind] += 1
    require(nodes['threshold']==set(nodes), 'orphan obligation')
    print('Dependency nodes',len(nodes),sorted(kinds.items()))


def size(table):
    return len(table), sum(m.bit_count() for m in table.values())


def read(path, removal=False):
    with (gzip.open if path.suffix == '.gz' else open)(path, 'rt', newline='') as stream:
        rows = csv.reader(stream)
        head = next(rows)
        if removal:
            require(len(head)==8 and head[:6]==HEADER[:6] and
                    head[6] in ('removed_Xmask','removed_mask','Xmask') and
                    head[7] in ('lemma','certificate'), (path,head))
        else:
            require(head==HEADER, (path,head))
        for line,r in enumerate(rows,2):
            require(len(r)==len(head), (path,line))
            key = tuple(map(int,r[:6]))
            mask = int(r[6])
            require(mask>0, (path,line))
            if removal:
                require(r[7].strip(), (path,line))
            else:
                require(tuple(map(int,r[7:])) == ((mask & -mask).bit_length()-1,
                        mask.bit_length()-1,(mask>>67)&16383), (path,line,'metadata'))
            yield key,mask,r[7]


def roster(path):
    table = {}
    for key,m,_ in read(path):
        require(key not in table, ('duplicate',key))
        table[key] = m
    return table


def project(tmp):
    get = archive(tmp)
    ledger(get)
    base = Path('integration/round5/update/Reduced.csv.gz')
    require(get(base)==(ROOT/base).read_bytes(), 'round-five input changed')
    (tmp/base).parent.mkdir(parents=True)
    (tmp/base).write_bytes(get(base))
    table = roster(tmp/base)
    require(size(table)==SIZES[0], 'round five')
    print('Round 5', *size(table))
    stages = ['hall/edge109/closure'] + [
        f'critical_transfer/round{i}' for i in (9,10,12,13,14,15,17)]
    for stage,expected in zip(stages,SIZES[1:],strict=True):
        folder = tmp/stage
        folder.mkdir(parents=True)
        for f in ['Impact.py','After.csv.gz'] + (['Frontier.csv','Frontier.py'] if stage.endswith('17') else []):
            (folder/f).write_bytes(get(stage+'/'+f))
        for f in sorted(folder.glob('*.py')):
            subprocess.run([sys.executable,'-I','-B',str(f)],cwd=folder,
                           stdout=subprocess.DEVNULL,check=True)
        new = roster(folder/'After.csv.gz')
        require(size(new)==expected and all(table.get(k)==m for k,m in new.items()),stage)
        print(stage,*size(new),'removed',size(table)[1]-size(new)[1])
        table = new
    raw = (folder/'After.csv.gz').read_bytes()
    require(hashlib.sha256(raw).hexdigest()==PIN, 'round 17 hash')
    for h in (39,40):
        branch = ROOT/'by_high'/f'H{h}'
        require((branch/'Round17.csv.gz').read_bytes()==raw, (h,'copy'))
        require((branch/'Populations.csv').read_bytes()==get(stages[-1]+'/Populations.csv'),
                (h,'population table'))
    return table


def subtract(table,key,mask):
    require(mask>0 and key in table and not (mask & ~table[key]),
            ('missing key, foreign bit or duplicate', key,mask))
    table[key] ^= mask
    if not table[key]:
        del table[key]


def coverage(table):
    require({k[0] for k in table}==set(range(35,41)), 'height range')
    decisions = []
    for h,expected in enumerate(SLICES,35):
        live = {k:m for k,m in table.items() if k[0]==h}
        require(size(live)==expected,h)
        folder = ROOT/'by_high'/f'H{h}'
        stages = ('','active28','overlap','spanning') if h==38 else ('',)
        counts = Counter()
        for stage in stages:
            part = folder/stage
            name = 'Removals' if h==37 else 'Removed'
            suffix = '.csv.gz' if h==38 else '.csv'
            for key,mask,reason in read(part/(name+suffix),True):
                subtract(live,key,mask)
                counts[reason] += mask.bit_count()
                while mask:
                    bit = mask & -mask
                    decisions.append((*key,bit.bit_length()-1,stage,reason))
                    mask ^= bit
            after = 'After' if h in (36,38) else 'Residual'
            require(live==roster(part/(after+suffix)), (h,stage,'residual'))
        require(not live and counts.total()==expected[1],h)
        print(h,*expected,'remaining',*size(live),'certificates',len(counts))
    out = io.StringIO()
    csv.writer(out,lineterminator='\n').writerows(sorted(decisions))
    require(len(decisions)==size(table)[1], 'decision count')
    digest = hashlib.sha256(out.getvalue().encode()).hexdigest()
    require(digest=='25c8e6c853c6bfe69f4b88f0e6b5480a79026978ecfc9ba989f9ab7afe6ba44a',
            'decision labels changed')
    print('decisions',len(decisions),'SHA256',digest)


def negative_tests():
    key = (39,28,28,28,28,1)
    live = {key:5}
    subtract(live,key,1)
    for k,mask in [(key,1),(key,2),(key,0),(key[:-1]+(2,),4)]:
        try:
            subtract(live,k,mask)
        except ValueError:
            continue
        raise RuntimeError('accepted invalid test')
    require(live=={key:4},'mutation')
    print('Rejected duplicate, hole, empty mask and wrong key')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    negative_tests()
    with tempfile.TemporaryDirectory() as tmp:
        coverage(project(Path(tmp)))
