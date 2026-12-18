"""Replay all lower-frontier arithmetic with assertions and no LP solver."""
from pathlib import Path
import re
import subprocess
import sys

if not __debug__:
    raise SystemExit("Python assertions must be enabled")

HERE = Path(__file__).resolve().parent
steps = [
    'Order67LowerFloors.py', 'Order67LowerOverlap.py', 'Order67StrictCut.py',
    'Order67Lower.py', 'Order67Colour29.py', 'Order67Small29.py',
]


def main():
    seen = {}
    for script in steps:
        print("Checking", script, flush=True)
        with subprocess.Popen([sys.executable, '-B', '-u', script], cwd=HERE,
                              stdout=subprocess.PIPE, text=True) as process:
            for line in process.stdout:
                print(line, end='', flush=True)
                match = re.fullmatch(r'(\S+\.json) (\d+) columns \d+ prices gap -?\d+ rounding \d+ upper (-?\d+)\s*', line)
                if match:
                    key, count, bound = match.groups()
                    assert key not in seen and int(bound) < 0
                    seen[key] = int(count)
        if process.returncode:
            raise SystemExit(f'{script} failed with status {process.returncode}')
    assert set(seen) == {p.name for p in (HERE / 'prices').glob('*.json')}
    assert len(seen) == 53
    print('PASS', len(seen), 'strict certificates over', sum(seen.values()), 'columns')


if __name__ == '__main__':
    main()
