"""Replay individual floors at 28 and 29. Publish the H38 projection."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys
import Step126

here = Path(__file__).resolve().parent
base = here.parents[1]

if not __debug__:
    raise RuntimeError('Enable assertions')

def call(script,*args):
    subprocess.run([sys.executable,'-B',script,*args],check=True,cwd=script.parent)

def replay(tmp):
    cache = Step126.inputs(tmp)
    assert sha256((cache/'seeds').read_bytes()).hexdigest()=='8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a'
    assert sha256((cache/'catalogue').read_bytes()).hexdigest()=='e4a25aab130ba8121227b15d9bbd20daad471bba24c79b163735a4bb4afc327c'
    call(here.parent/'active28/Check.py')
    # Boundary63 imports and runs the 62-edge checker first.
    call(base/'H39/Cycle.py','Populations.csv')
    call(base/'H39/Boundary63.py',cache)
    call(base/'H39/Short.py')
    call(base/'H39/Steps.py',cache,'125')
    call(here/'Step126.py',cache)
    call(base/'H36/Caps.py')
    exe = tmp/'star'
    subprocess.run(['g++','-std=c++17','-O3','-march=native','-DORDER=29',
                    base/'H36/Star.cpp','-o',exe],check=True)
    lines = subprocess.check_output([exe,cache/'seeds',cache/'catalogue'],text=True)
    print(lines,flush=True)
    assert [s.split() for s in lines.splitlines()] == [
        [str(i),str(n),str(v)] for i,(n,v) in enumerate(
        [(603091,-5),(11338642,-4),(38187,-3),(115838,-13),(39017,-1)],8)
    ] + [['strict','triangle','target','1789975995']]

if __name__=='__main__':
    emit = '--emit' in sys.argv
    if emit:
        sys.argv.remove('--emit')
    assert len(sys.argv) in (1,2)
    with TemporaryDirectory() as folder:
        replay(Path(folder))
    from Span29 import projection
    projection(emit)
