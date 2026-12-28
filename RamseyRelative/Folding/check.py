"""Run all folding controls in separate Python processes."""
from pathlib import Path
import subprocess
import sys

if __name__ == '__main__':
    root = Path(__file__).resolve().parents[2]
    for name in ('fold', 'chains', 'plan', 'credit', 'critical', 'paired'):
        script = f'RamseyRelative/Folding/{name}.py'
        print('python3 -B',script,flush=True)
        subprocess.run([sys.executable, '-B', script], cwd=root, check=True)
