"""Private, serial, Init-only check. Add --replay for the external searches."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
U = ROOT / 'order67_unified_interval'
LEAN = os.environ.get('LEAN', 'lean')
PIN = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
TARGET = 'order67_lean.histogram27.Consumer'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
HASHES = {
    'by_high/H39/I27.py': '3078d4da2ef211e9701b800447312b60c090fa2c8cb7c28f957fb9d947cda0d9',
    'active_contacts/round3/Weighted.cpp': 'cf14e6445c5e661d289512a62b7a220885e5e130a94f88e6db7dfa6d82a2ce85',
    'active_contacts/round3/TwoBare.cpp': 'd61947601dd1136f62f96d549b5569d19a011b93c9e8676adebd102d40544383',
    'pure_neighbourhoods/five/Caps.cpp': 'd6adc610baa84a6f8d31900a5b094c8b2a08efdb2841b6d08f9b6d99a9fcedf2',
}


def audit(log):
    expected = re.findall(r'^#print axioms ([\w.]+)$', (HERE / 'Consumer.lean').read_text(), re.M)
    reports = re.findall(
        r"^'Erdos151\.Order67\.Weighted27\.([^']+)' (?:does not depend on any axioms|"
        r"depends on axioms:\s*\[([^\]]*)\])$", log, re.M)
    if len(expected) != 50 or [name for name, _ in reports] != expected:
        raise SystemExit('Missing or unexpected axiom report')
    for name, names in reports:
        extra = {s.strip() for s in names.split(',') if s.strip()} - ALLOWED
        if extra:
            raise SystemExit(f'{name} has unexpected axioms {extra}')
    return len(reports)


def replays(tmp):
    for path, digest in HASHES.items():
        if sha256((U / path).read_bytes()).hexdigest() != digest:
            raise SystemExit('Source mismatch ' + path)
    start = monotonic()
    subprocess.run([sys.executable, '-B', U / 'by_high/H39/I27.py'], check=True)
    print(f'I27.py {monotonic()-start:.2f}s', flush=True)
    for path in ('pure_neighbourhoods/five/Caps.cpp', 'active_contacts/round3/TwoBare.cpp'):
        start = monotonic()
        binary = tmp / Path(path).stem
        subprocess.run(['g++', '-O3', '-std=c++17', U / path, '-o', binary], check=True)
        subprocess.run([binary], check=True)
        print(f'{path} {monotonic()-start:.2f}s', flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    version = subprocess.check_output([LEAN, '--version'], text=True)
    if PIN not in version or 'version 4.33.1,' not in version:
        raise SystemExit('Expected Lean 4.33.1 at ' + PIN)
    print(version.strip(), flush=True)
    start = monotonic()
    subprocess.run([sys.executable, '-B', HERE / 'Extract.py'], check=True)
    print(f'Certificate regeneration {monotonic()-start:.2f}s', flush=True)
    with TemporaryDirectory(prefix='histogram27-') as directory:
        tmp = Path(directory)
        if args.replay:
            replays(tmp)
        env = dict(os.environ, LEAN_PATH=directory)
        done = set()
        start = monotonic()

        def build(module):
            if module == 'Init' or module in done:
                return
            if not module.startswith('order67_lean.'):
                raise SystemExit('Unexpected dependency ' + module)
            src = Path(module.replace('.', '/') + '.lean')
            raw = (ROOT / src).read_text(encoding='utf8')
            for dep in re.findall(r'^import\s+([\w.]+)', raw, re.M):
                build(dep)
            before = monotonic()
            cmd = [LEAN, '-j1', '-s65536', '-DElab.async=false',
                   '-DwarningAsError=true', '--root=' + str(ROOT)]
            if module != TARGET:
                obj = tmp / src.with_suffix('.olean')
                obj.parent.mkdir(parents=True, exist_ok=True)
                cmd += ['-o', str(obj)]
            run = subprocess.run([*cmd, str(src)], cwd=ROOT, env=env, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(src, f'{monotonic()-before:.2f}s', flush=True)
            if run.stdout:
                print(run.stdout, end='')
            run.check_returncode()
            done.add(module)
            if module == TARGET:
                reports = audit(run.stdout)
                print(f'Checked {len(done)} modules and {reports} axiom reports in {monotonic()-start:.2f}s')

        build(TARGET)


if __name__ == '__main__':
    main()
