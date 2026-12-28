"""Run the independent finite controls from any directory, with assertions on."""
from pathlib import Path
import subprocess
import sys

if __name__ == '__main__':
    root = Path(__file__).resolve().parents[2]
    for name in ('joint', 'switch', 'live', 'blocker', 'release', 'hitting', 'screen'):
        script = f'RamseyRelative/Traces/{name}.py'
        print('python3 -B', script, flush=True)
        subprocess.run([sys.executable, '-B', script], cwd=root, check=True)
