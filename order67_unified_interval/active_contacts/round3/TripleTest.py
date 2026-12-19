"""Run from the repository with the specialist inputs available."""
from pathlib import Path
from hashlib import sha256
import subprocess
import tempfile

# Use the same base enumeration as in EightThree.
def check(directory):
    src = (directory / 'EightThree.cpp').read_bytes()
    assert sha256(src).hexdigest() == '3a5265bd1d629ebde7a946bb116fd63e07e42bb5229b658cd824a0553c9d18a2'
    code = src.decode()
    insertion = '''
    // A third member of this private group must be compatible with
    // both earlier members against every safe five. Against every
    // safe four it must cover an edge whenever the pair missed it.
    for(const auto &p:rows)for(int x:sets)if(x>=p.b) {
        bool ok=true;
        for(int s:fives)if(ind[s&x]&&(ind[s&p.a]||ind[s&p.b])){ok=false;break;}
        if(!ok)continue;
        for(int i=0;i<int(fours.size());i++)
            if(p.open[i]&&ind[fours[i]&x]){ok=false;break;}
        assert(!ok);
    }
    return;
'''
    assert code.count('    sort(rows.begin()')==1
    code=code.replace('    sort(rows.begin()',insertion+'    sort(rows.begin()')
    code=code.replace('for(int kind=0;', 'for(int kind=4;')
    with tempfile.TemporaryDirectory() as tmp:
        app=Path(tmp)/'check'
        subprocess.run(['g++','-std=c++17','-O3','-x','c++','-','-o',str(app)],
                       input=code.encode(),check=True)
        lines=subprocess.check_output([str(app)],text=True).splitlines()
        assert len(lines)==4
        for line,c in zip(lines,(278,0,770,0)):
            assert f'classes {c},' in line
            print(line.split(', prefixes')[0])
    print('No private triple on any two-bare base of order nine.')
if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    check(Path(__file__).resolve().parents[2]/'inactive_recurrence'/'closure43')
