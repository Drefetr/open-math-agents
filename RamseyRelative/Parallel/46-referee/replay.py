"""Verify the pinned inputs and replay their transcripts. Run with python3 -B."""
import json
import os
from pathlib import Path
from hashlib import sha1
import resource
import subprocess
import sys

if not __debug__:
    raise RuntimeError("enable assertions")
here = Path(__file__).resolve().parent
root = here.parents[1]
overlay = Path(sys.argv[1]).resolve()   # .../RamseyRelative/Parallel
parts = {
    '19-spoke': ('2564b22e1ba4a211bc38826645fd543697115336', None),
    '20-batch': ('ae5f8dd92a9f1c3cc93ef5b5362f16b1543e4ffb', {'check.py', 'cover.py'}),
    '31-exchange': ('dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500', None),
    '32-triple': ('8de4ff9b1aa96d8dc808a4f2515e2a114f3a4088', None),
    '33-search': ('f6ef49aef8c2686b0facf1094caf7ea4e99ef036', {'host.py', 'verify.py'}),
}
seen = set()
for n in (24, 36):
    ledger = root / 'Parallel' / f'{n}-synthesis' / 'Sources.json'
    for branch in json.loads(ledger.read_text())['branches']:
        for name, digest in branch['files'].items():
            p = Path(name).relative_to('RamseyRelative/Parallel')
            key = p.parts[0]
            if key not in parts:
                continue
            sha, only = parts[key]
            assert sha == branch['sha']
            if only and p.name not in only:
                continue
            data = (overlay / p).read_bytes()
            assert sha1(b'blob %d\0' % len(data) + data).hexdigest() == digest, p
            seen.add(p)
assert len(seen) == 29 and {p.parts[0] for p in seen} == parts.keys()
print('matched pinned blobs', len(seen), flush=True)


def limits():
    resource.setrlimit(resource.RLIMIT_CPU, (120, 120))
    resource.setrlimit(resource.RLIMIT_AS, (1 << 30, 1 << 30))


def run(folder, *args):
    return subprocess.check_output([sys.executable, '-B', *args], cwd=folder,
                                   env=dict(os.environ, PYTHONHASHSEED='0'),
                                   timeout=180, preexec_fn=limits)


def check(folder, log, *jobs):
    out = b''.join(run(folder, *job) for job in jobs)
    assert out == (folder / log).read_bytes(), (folder, log)
    print('matched', folder.name + '/' + log, flush=True)


check(overlay / '19-spoke', 'Checks.txt', ['check.py'])
for log, job in (('Checks.txt', 'check.py'), ('Witnesses.json', 'produce.py'),
                 ('SwitchChecks.txt', 'verify_switches.py'), ('SwitchProof.json', 'switches.py')):
    check(overlay / '31-exchange', log, [job])
check(overlay / '32-triple', 'Checks.txt', ['rows.py'], ['verify.py'],
      ['debt.py', overlay / '20-batch'])
check(overlay / '32-triple', 'TwoEdits.txt', ['two_edits.py'])
check(root / 'Parallel/36-synthesis', 'Local.txt', ['local.py', overlay])
traces = (root / 'Traces/Checks.txt').read_bytes()
live = traces.split(b'python3 -B RamseyRelative/Traces/live.py\n')[1].split(b'python3 -B ')[0]
assert live == run(root / 'Traces', 'live.py')
print('matched Traces/Checks.txt (live.py)', flush=True)
sys.stdout.buffer.write(run(here, 'audit.py', overlay / '31-exchange/SwitchProof.json'))
