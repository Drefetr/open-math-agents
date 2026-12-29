"""Clean Std replay of the 94 shared base, the forest and the new proofs."""
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PREFIX = 'RamseyRelative/Parallel/'
PINS = {name: sha for sha, name in
        (line.split() for line in (HERE/'Pins.txt').read_text().splitlines())}
BASE = '87c8681278f2e15bf684953322c1deff75651eba'
OWN = 'Basic110 Certify110 Seed110 Shape110 Restore110 Expose110 Double110 Iterate110'.split()


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def git(*args):
    return sp.check_output(['git', '-C', ROOT, *args])


def stage(build):
    """Read the projection of the staged tree needed here, also on shallow clones."""
    require(PINS['94-synthesis'] == BASE, 'Unexpected reference')
    require(git('rev-parse', BASE+':').strip() == b'05d868069cad3235d1ec9783d77e9770db1e0292',
            'Wrong reference tree')
    sources = {}
    for i in (12, 24, 48, 60, 77, 94):
        data = git('show', f'{BASE}:{PREFIX}{i}-synthesis/Sources.json')
        for row in json.loads(data)['branches']:
            sources[row['ref'].removeprefix('research/rr-')] = row
    for name, pin in PINS.items():
        require(git('rev-parse', pin+'^{commit}').decode().strip() == pin, name)
        if pin != BASE:
            require(sources[name]['sha'] == pin, 'Wrong pin '+name)
        print(pin, name, flush=True)

    def copy(folder, file, out=None):
        pin = PINS.get(folder, BASE)
        path = (PREFIX if not folder.startswith('../') else 'RamseyRelative/')
        path += folder.removeprefix('../') + '/' + file
        if pin != BASE:
            entry = sources[folder]['files'][path]
            digest = entry[1] if isinstance(entry, list) else entry
            require(git('rev-parse', pin+':'+path).decode().strip() == digest, path)
        dest = build/(out or file)
        require(not dest.exists(), 'Module collision '+file)
        dest.write_bytes(git('show', pin+':'+path))

    def check(manifest):
        sp.run(['sha256sum', '--check', '--strict', '--quiet', manifest], cwd=build, check=True)

    copy('../DegreeThree', 'Candidates.lean')
    copy('../Components', 'Capacity.lean')
    for f in ('Capacity.patch', 'FiniteCount.lean', 'SevenSites.lean', 'Obstruction.lean'):
        copy('11-lean', f)
    copy('23-lean', 'Rank.lean')
    copy('47-lean', 'Assembly.lean')
    copy('47-lean', 'Inputs.sha256')
    check('Inputs.sha256')
    sp.run(['patch', '--batch', '--fuzz=0', 'Capacity.lean', '-i', 'Capacity.patch'],
           cwd=build, check=True)
    copy('48-synthesis', 'Four.lean')
    copy('77-synthesis', 'Cut77.lean')
    for folder in ('59-gap', '68-thirteen', '69-return'):
        for path in sorted(sources[folder]['files']):
            if path.endswith('.lean'):
                copy(folder, Path(path).name)
    for folder in ('68-thirteen', '69-return'):
        copy(folder, 'Inputs.sha256', folder+'.sha256')
        check(folder+'.sha256')
    modules = [Path(line.split()[1]).stem for line in
               (build/'69-return.sha256').read_text().splitlines()] + ['Audit68', 'Cut77']
    require(len(modules) == len(set(modules)) == 44, 'Base inventory')
    copy('94-synthesis', 'lean.py', 'driver94.py')
    copy('94-synthesis', 'Joint94.lean')
    for f in ('Forest86.lean', 'Audit86.lean', 'check.py'):
        copy('86-forest', f)
    print('PASS staged pins and 47, 68, 69 manifests', flush=True)
    return modules + ['Forest86', 'Audit86', 'Joint94']


def main(build):
    os.environ.update(LC_ALL='C', LEAN_NUM_THREADS='2', ELAN_TOOLCHAIN='leanprover/lean4:v4.33.1')
    os.environ.pop('LEAN_PATH', None)
    bin_dir = Path(sp.check_output(['lean', '--print-prefix'], text=True).strip())/'bin'
    version = sp.check_output([bin_dir/'lean', '--version'], text=True).strip()
    require('version 4.33.1,' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version,
            version)
    print(version, flush=True)
    modules = stage(build)
    for control in (build/'check.py', HERE/'control.py'):
        sp.run([sys.executable, '-B', control], cwd=build, check=True)
    os.environ['LEAN_PATH'] = str(build)
    spec = importlib.util.spec_from_file_location('driver94', build/'driver94.py')
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    driver.bin_dir, driver.build = bin_dir, build
    for name in modules:
        reports = driver.check_module(name)
        print('PASS', name, len(reports), flush=True)
    public = []
    for name in OWN + ['Audit110']:
        f = HERE/(name+'.lean')
        require(not (build/f.name).exists(), name)
        shutil.copyfile(f, build/f.name)
        src = f.read_text()
        if name != 'Audit110':
            public.extend(re.findall(r'^theorem (\S+)', src, re.M))
        else:
            checks = re.findall(r'^#check (\S+)', src, re.M)
            reports = re.findall(r'^#print axioms (\S+)', src, re.M)
            require(checks == reports and len(set(checks)) == len(checks)
                    and set(public) <= set(checks), 'Missing exports '+str(set(public)-set(checks)))
        result = driver.check_module(name)
        print('PASS', name, len(result), flush=True)
    print('PASS all', len(public), 'public theorems covered', flush=True)
    sp.run([bin_dir/'lean', '-j2', '-DwarningAsError=true', 'Audit110.lean'], cwd=build, check=True)
    all_modules = modules + OWN + ['Audit110']
    (build/'All110.lean').write_text(''.join('import '+m+'\n' for m in all_modules))
    driver.check_module('All110')
    print('PASS individual kernel replay of', len(all_modules)+1, 'modules', flush=True)
    sp.run([bin_dir/'leanchecker', '-v', '--fresh', 'All110'], cwd=build, check=True)
    print('PASS fresh replay including imports')


if __name__ == '__main__':
    with TemporaryDirectory() as tmp:
        main(Path(tmp))
