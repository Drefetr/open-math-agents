"""One-command verification from the pinned project tree. GNU C++17 and Python 3.10+."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import os
import subprocess
import sys

here = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Assertions required")


def run(*cmd, **kwargs):
    return subprocess.run(cmd,check=True,**kwargs)


def check(tmp, jobs):
    caps = here.parents[3]/'pure_neighbourhoods/five/Caps.cpp'
    assert sha256(caps.read_bytes()).hexdigest()=='d6adc610baa84a6f8d31900a5b094c8b2a08efdb2841b6d08f9b6d99a9fcedf2'

    def build(name):
        run('g++','-O3','-march=native','-std=c++17',here/(name+'.cpp'),'-o',tmp/name)
        return tmp/name

    def six():
        out = run(build('Six'),stdout=subprocess.PIPE,text=True).stdout
        assert out.splitlines()==['cores 1316 single rows 16304 graph classes 70343',
                                  'bases 70343 pairs 1880541 prefixes 4126 27079 15 0 0 0']
        print(out,end='',flush=True)

    def small():
        out = run(build('Small'),stdout=subprocess.PIPE).stdout
        assert out==(here/'Small.txt').read_bytes()
        print('Verified Small.txt',flush=True)

    def census():
        with (tmp/'bases').open('wb') as f:
            run(build('census'),stdout=f)
        assert sha256((tmp/'bases').read_bytes()).hexdigest()=='730ad644015cbd1e9c5725155f04a744ca1c6a40529119969fba94758c28088a'
        print('Verified 357102 distinct two-bare bases',flush=True)

    def shard(i):
        with (tmp/'bases').open('rb') as f:
            row = run(tmp/'SevenPair',str(i),str(jobs),stdin=f,stdout=subprocess.PIPE,
                      stderr=subprocess.PIPE,text=True).stdout.split()
        assert len(row)==11 and row[0]=='bases' and row[2]=='prefixes'
        assert int(row[1])==len(range(i,357102,jobs))
        return [int(row[1]),*map(int,row[3:])]

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        more = [pool.submit(task) for task in (census,small,six)]
        build('SevenPair')
        for future in more:
            future.result()
        totals = list(map(sum,zip(*pool.map(shard,range(jobs)))))
    print('SevenPair bases and prefixes from seven to zero remaining',*totals,flush=True)
    assert totals==[357102,294040,7057685,10972691,2559921,1620811,3317526,1171237,0]


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=min(os.cpu_count() or 1,6))
    args = parser.parse_args()
    assert 1<=args.jobs<=357102
    with TemporaryDirectory() as path:
        check(Path(path),args.jobs)
    for file in ('Exchange.py','Transfer.py'):
        run(sys.executable,'-B',here/file)
