"""Run the pinned Python controls outside the source checkout."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import os
import subprocess
import sys

SUITES = {
    '22-referee': 'audit',
    '13-pivot': 'core check',
    '14-fourrows': 'check contacts example',
    '15-three': 'check',
    '16-edge': 'check plant pivot contacts',
    '17-topology': 'check example',
    '18-blocked': 'check',
    '19-spoke': 'check',
    '20-batch': 'check ../08-batch/check',
    '21-search': 'regenerate.sh',
}

def run(directory, command):
    child = subprocess.run(command, cwd=directory, capture_output=True,
                           env=dict(os.environ, PYTHONHASHSEED='0', PYTHONOPTIMIZE=''))
    if child.returncode != 0:
        raise RuntimeError((directory, command, child.stdout[-1500:],child.stderr[-1500:]))
    return child.stdout

def verify(directory, actual, filename='Checks.txt'):
    expected = (directory/filename).read_bytes()
    if actual != expected:
        raise ValueError((directory,filename,actual[-500:]))
    return f'{directory.name}/{filename}  {sha256(actual).hexdigest()}  MATCH'

def replay(name):
    here = base/name
    if name == '21-search':
        log = run(here,['bash','regenerate.sh']).decode()
        if 'All replays matched' not in log:
            raise ValueError(log)
        return log + verify(here, run(here,[sys.executable,'-B','check.py']))
    return verify(here, b''.join(run(here,[sys.executable,'-B',a+'.py'])
                                 for a in SUITES[name].split()))

if __name__ == '__main__':
    base = Path(sys.argv[1]).resolve()  # staged RamseyRelative/Parallel
    with ThreadPoolExecutor(3) as pool:
        for result in pool.map(replay,SUITES):
            print(result,flush=True)
    prior = base/'12-synthesis'
    controls = b''
    for item in ('device','hybrid','batches'):
        controls += ('python3 -B '+item+'.py\n').encode()
        controls += run(prior,[sys.executable, '-B',item+'.py'])
    print(verify(base/'22-referee',controls,'Controls.txt'),flush=True)
    print(verify(base/'22-referee',run(prior,[sys.executable,'-B','replay.py',str(base.parent)]),'Replay.txt'),flush=True)
    print('All transcripts matched')
