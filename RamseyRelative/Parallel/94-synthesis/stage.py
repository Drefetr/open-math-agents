"""Verify Round 7 against the published Round 6 tree. Never merge a branch."""
import argparse
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import subprocess as sp
import tarfile

HERE = Path(__file__).resolve().parent
PREFIX = 'RamseyRelative/Parallel/'
BASE = '2769369847204c86047042aa5c5c99864268f210'
BASE_TREE = '74de6b7f5a1b0aa5eb8c25ea9841e05582e2ac91'
PREV = '77-synthesis'
NAMES = ('78-return 79-tips 80-completion 81-weak 82-incidence 83-deficit '
         '84-rows 85-critical 86-forest 87-twins 88-six '
         '89-unequal 90-path 91-redirect 92-equality 93-twostep').split()
REPO = 'Drefetr/open-math-agents'


def require(test, label):
    if not test:
        raise ValueError(label)


def git(*args):
    return sp.check_output(['git', '-C', HERE.parents[2], *args])


def record(name, pin=None):
    ref = 'research/rr-' + name
    folder = PREFIX + name + '/'
    if pin is None:
        pin = git('rev-parse', 'refs/remotes/origin/' + ref).decode().strip()
    history, parent = [], BASE
    for line in git('rev-list','--reverse','--parents',BASE+'..'+pin).decode().splitlines():
        sha, *parents = line.split()
        require(parents == [parent], ('parent', sha, parents))
        paths = git('diff','--name-only','--no-renames',parent,sha).decode().splitlines()
        require(all(f.startswith(folder) for f in paths), ('paths', sha))
        raw = git('diff-tree','-r','--raw','--no-renames',parent,sha).decode()
        for change in raw.splitlines():
            info, path = change.split('\t')
            old, mode, _, _, status = info.split()
            require(path.startswith(folder) and status in ('A','M') and
                    old in (':000000',':100644',':100755') and mode in ('100644','100755'),
                    ('individual diff',sha,change))
        history.append(sha)
        parent = sha
    require(history and parent == pin, ('empty',name))
    files = {}
    for line in git('ls-tree','-r',pin,'--',folder).decode().splitlines():
        entry, path = line.split('\t')
        mode, kind, digest = entry.split()
        require(kind == 'blob' and mode in ('100644','100755'), ('mode',path))
        files[path] = [mode, digest]
    status = git('diff','--name-status','--no-renames',BASE,pin).decode().splitlines()
    require(files and sorted(status)==sorted('A\t'+f for f in files),('diff',name))
    return dict(ref=ref, sha=pin, commits=len(history), history=history, files=files)


def manifest():
    require(git('rev-parse',BASE+':').decode().strip()==BASE_TREE, 'base tree')
    return dict(repo=REPO, base=BASE, tree=BASE_TREE, branches=[record(n) for n in NAMES])


def verify(path, mode, digest):
    data = path.read_bytes()
    require(hashlib.sha1(b'blob %d\0' % len(data)+data).hexdigest()==digest, ('blob',path))
    require(bool(path.stat().st_mode & 0o100)==(mode=='100755'), ('mode',path))


def stage(out):
    pins = json.loads((HERE/'Sources.json').read_text())
    require((pins['repo'],pins['base'],pins['tree'])==(REPO,BASE,BASE_TREE), 'pin')
    require(git('rev-parse',BASE+':').decode().strip()==BASE_TREE, 'base tree')
    for entry in git('ls-tree','-r',BASE,'--',PREFIX+PREV+'/').decode().splitlines():
        meta, file = entry.split('\t')
        mode, kind, sha = meta.split()
        require(kind=='blob',file)
        verify(HERE.parents[2]/file,mode,sha)
    spec = importlib.util.spec_from_file_location('previous', HERE.parent/PREV/'stage.py')
    prev = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(prev)
    prev.stage(out)
    prev.export(out,BASE,PREFIX+PREV,prev.tree(BASE,PREFIX+PREV))
    total, commits = 0, 0
    for name, row in zip(NAMES,pins['branches'],strict=True):
        pin = row['sha']
        require(row==record(name,pin), ('record',name))
        where = out/PREFIX/name
        where.mkdir(exist_ok=False)
        raw = git('archive',pin+':'+PREFIX+name)
        with tarfile.open(fileobj=io.BytesIO(raw)) as tf:
            tf.extractall(where,filter='data')
        files = row['files']
        require({str(f.relative_to(out)) for f in where.rglob('*') if f.is_file()}==set(files),name)
        for file, (mode, sha) in files.items():
            verify(out/file,mode,sha)
        total += len(files)
        commits += row['commits']
        print(pin,name,row['commits'],'commits',len(files),'files verified',flush=True)
    print('Round 7:',len(NAMES),'heads',commits,'commits',total,'additions')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('destination',nargs='?',type=Path)
    parser.add_argument('--snapshot',action='store_true',help='inspect fetched remote refs')
    args = parser.parse_args()
    if args.snapshot:
        print(json.dumps(manifest(),indent=2))
    elif args.destination:
        stage(args.destination.resolve())
    else:
        parser.error('Choose an unused directory or --snapshot')
