"""Stage the six rounds in an unused directory. Never check out or merge a participant."""
import argparse
import hashlib
import io
import json
from pathlib import Path
import subprocess as sp
import tarfile

HERE = Path(__file__).resolve().parent
BASE = 'ec36dac83749dea747cebcba658966d24645b8a3'
PREFIX = 'RamseyRelative/Parallel/'
NAMES = ('61-critical 62-component 63-cuts 64-thick 65-six 66-weak 67-crossing '
         '68-thirteen 69-return 70-partite 71-negative 72-core 73-leaves '
         '74-switches 75-outer 76-assembly').split()
REPO = 'Drefetr/open-math-agents'


def git(*args):
    return sp.check_output(['git', '-C', HERE.parents[2], *args])


def require(test, detail):
    if not test:
        raise ValueError(detail)


def tree(pin, path):
    files = {}
    for row in git('ls-tree', '-r', '--full-tree', pin, '--', path + '/').decode().splitlines():
        fields, name = row.split('\t')
        mode, kind, sha = fields.split()
        require(kind == 'blob' and mode in ('100644','100755'), name)
        files[name] = sha
    require(files, path)
    return files


def record(base, name, pin=None):
    ref = 'research/rr-' + name
    folder = PREFIX + name
    if pin is None:
        pin = git('rev-parse', 'refs/remotes/origin/' + ref).decode().strip()
    history, parent = [], base
    for row in git('rev-list','--reverse','--parents', base+'..'+pin).decode().splitlines():
        sha, *parents = row.split()
        require(parents == [parent], ('parent', sha))
        diff = git('diff','--name-only','--no-renames',parent,sha).decode().splitlines()
        require(all(f.startswith(folder+'/') for f in diff), ('path', sha))
        history.append(sha)
        parent = sha
    require(history and parent == pin, name)
    files = tree(pin, folder)
    status = git('diff','--name-status','--no-renames',base,pin).decode().splitlines()
    require(sorted(status) == sorted('A\t'+f for f in files), ('diff', name))
    return dict(ref=ref, sha=pin, commits=len(history), history=history, files=files)


def export(out, pin, folder, files):
    dest = out / folder
    dest.mkdir(parents=True, exist_ok=False)
    raw = git('archive', pin+':'+folder)
    with tarfile.open(fileobj=io.BytesIO(raw)) as archive:
        archive.extractall(dest, filter='data')
    actual = {str(f.relative_to(out)) for f in dest.rglob('*') if f.is_file()}
    require(actual == set(files), ('inventory', folder))
    for name in actual:
        data = (out / name).read_bytes()
        digest = hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest()
        require(digest == files[name], ('blob', name))
    print(pin, folder, len(files), 'files verified', flush=True)


def manifest():
    previous = json.loads(git('show',BASE+':'+PREFIX+'60-synthesis/Sources.json'))
    old, = (x for x in previous['branches'] if x['ref'] == 'research/rr-58-audit')
    add = record(previous['base'],'58-audit')
    require(old['sha'] in add['history'], '58 ancestry')
    return dict(repo=REPO, base=BASE, branches=[record(BASE,n) for n in NAMES],
                supplement=dict(base=previous['base'], replaces=old['sha'], branch=add))


def stage(out):
    pins = json.loads((HERE/'Sources.json').read_text())
    require(pins['base'] == BASE and pins['repo'] == REPO, 'base')
    out.mkdir(parents=True, exist_ok=False)
    export(out, BASE, 'RamseyRelative', tree(BASE,'RamseyRelative'))
    for number in (12,24,36,48,60):
        prev = json.loads((out/PREFIX/f'{number}-synthesis/Sources.json').read_text())
        for row in prev['branches']:
            name = row['ref'].split('rr-',1)[1]
            sha = row['sha']
            if name == '58-audit':
                sup = pins['supplement']
                require(sup['base']==prev['base'] and sup['replaces']==sha, '58 base')
                row = sup['branch']
                require(sha in row['history'] and row == record(prev['base'],name,row['sha']), '58 history')
                sha = row['sha']
            else:
                git('merge-base','--is-ancestor',prev['base'],sha)
                require(int(git('rev-list','--count',prev['base']+'..'+sha))==row['commits'],name)
                status = git('diff','--name-status','--no-renames',prev['base'],sha).decode().splitlines()
                require(sorted(status)==sorted('A\t'+f for f in row['files']),name)
            export(out,sha,PREFIX+name,row['files'])
    for name,row in zip(NAMES,pins['branches'],strict=True):
        require(row==record(BASE,name,row['sha']),name)
        export(out,row['sha'],PREFIX+name,row['files'])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('destination',nargs='?',type=Path)
    parser.add_argument('--snapshot',action='store_true',help='Print current pin data to stdout for review')
    args = parser.parse_args()
    if args.snapshot:
        print(json.dumps(manifest(),indent=2))
    elif args.destination:
        stage(args.destination.resolve())
    else:
        parser.error('Choose an unused directory or --snapshot')
