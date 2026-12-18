"""Specialise the audited selection recurrence, in scratch space only."""
import csv, hashlib, subprocess, sys
from pathlib import Path
from tempfile import TemporaryDirectory

def run(out):
    source=Path(__file__).resolve().parents[1]/'simultaneous_selection'/'Tree.cpp'
    raw=source.read_text()
    assert hashlib.sha256(raw.encode()).hexdigest()=='eea1919f062941c1a91e08647eec5ed504d1237f818818e002e2380055af3ff3'
    tab={}
    with TemporaryDirectory() as work:
        for rate in (14,10,6,0):
            text=raw.replace('EMAX=82','EMAX=52').replace('if(2*e>t &&','if(e>=16 && 2*e>t &&')
            text=text.replace('(5-y)*delta',f'(5-y)*{rate}')
            if not rate:
                text=text.replace('terminalLoss[j]=(1336-52*j)*K-r;',
                                  'terminalLoss[j]=(1336-52*j-4*T[j])*K;')
                text=text.replace('assert(terminalLoss[1]==12);','assert(terminalLoss[1]==-12*K);')
            path=Path(work)/'price.cpp'
            exe=Path(work)/'price'
            path.write_text(text)
            subprocess.run(['g++','-O3','-std=c++17',str(path),'-o',str(exe)],check=True)
            data=subprocess.check_output([str(exe),'25'],text=True)
            for row in csv.DictReader(data.splitlines()):
                key=tuple(int(row[k]) for k in ('a','E','D'))
                tab.setdefault(key,[]).append(29*1336-int(row['L']))
            print('Bare rate',rate,len(tab),'states',flush=True)
    assert tab[29,46,47][:3]==[37233,37249,37265]
    with open(out,'w') as f:
        for key,v in sorted(tab.items()):
            assert len(v)==4 and v[3]%29==0
            print(*key,*v[:3],v[3]//29,file=f)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    run(sys.argv[1])
