"""Run in a staged overlay. Pinned directories are inputs and stay read-only."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import hashlib
import os
import subprocess
import sys
import tempfile

def require(test, message):
    if not test:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def run(directory, name, *args):
    cmd = [sys.executable, '-B', name+'.py', *map(str,args)]
    # The original 03 script prepends RamseyRelative/, shadowing its
    # sibling replay.py. Bind the sibling first, without source changes.
    if directory.name == '03-frontier' and name == 'plant':
        cmd = [sys.executable, '-B', '-c',
               "import replay, runpy; runpy.run_path('plant.py',run_name='__main__')"]
    p = subprocess.run(cmd, cwd=directory, capture_output=True, check=False,
                       env=dict(os.environ, PYTHONHASHSEED='0', PYTHONOPTIMIZE=''))
    if p.returncode:
        raise RuntimeError((cmd, p.stdout[-1000:], p.stderr[-1500:]))
    return p.stdout

def suite(item):
    path, scripts = item
    directory = root / path
    log = b''
    for script in scripts.split():
        if path == 'Components':
            log += f'python3 -B RamseyRelative/Components/{script}.py\n'.encode()
        if path.endswith('09-search'):
            log += f'python3 -B {script}.py\n'.encode()
        log += run(directory, script)
    reference = directory / 'Checks.txt'
    if reference.exists():
        require(log == reference.read_bytes(), 'Transcript differs at '+path)
    result = [f"{path}  {sha(log)}  "+('exact' if reference.exists() else 'ran')]
    if not reference.exists():
        result.append(log.decode().rstrip())
    if path.endswith('09-search'):
        with tempfile.TemporaryDirectory() as t:
            host, cert = [Path(t)/s for s in ('host.json','cert.json')]
            host.write_bytes(subprocess.check_output([sys.executable, '-B', '-c',
                'from compact import compact; import json; print(json.dumps(compact(True)))'],cwd=directory))
            cert.write_bytes(run(directory, 'decide', host))
            result.append(run(directory, 'decide', host, '--verify', cert).decode().rstrip())
    return '\n'.join(result)

jobs = {
    'Components':'forcing plant flips gadget rank',
    'Parallel/01-release':'check',
    'Parallel/02-resilient':'check two',
    'Parallel/03-frontier':'replay plant',
    'Parallel/04-signed':'check',
    'Parallel/05-free':'check',
    'Parallel/06-topology':'topology tests',
    'Parallel/08-batch':'check',
    'Parallel/09-search':'local_bound family slots check',
    'Parallel/10-audit':'referee one_contact',
}

if __name__ == '__main__':
    root = Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path(__file__).resolve().parents[2]
    with ThreadPoolExecutor(4) as pool:
        for log in pool.map(suite,jobs.items()):
            print(log,flush=True)
