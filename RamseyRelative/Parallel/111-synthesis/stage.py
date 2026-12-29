"""Verify Round 8 against the published Round 7 tree. Never merge a branch."""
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
BASE = '87c8681278f2e15bf684953322c1deff75651eba'
BASE_TREE = '05d868069cad3235d1ec9783d77e9770db1e0292'
PREV = '94-synthesis'
NAMES = ('95-spanning 96-split 97-owners 98-trim 99-support 100-sites '
         '101-exchange 102-pentagon 103-incidence 104-deficit 105-separator '
         '106-unequal 107-balanced 108-nine 109-restore 110-prepared').split()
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
    for line in git('ls-tree','-r',BASE,'--',PREFIX+PREV+'/').decode().splitlines():
        meta, file = line.split('\t')
        mode, kind, sha = meta.split()
        (out/file).parent.mkdir(parents=True,exist_ok=True)
        (out/file).write_bytes(git('cat-file','blob',sha))
        (out/file).chmod(0o755 if mode=='100755' else 0o644)
        verify(out/file,mode,sha)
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
    print('Round 8:',len(NAMES),'heads',commits,'commits',total,'additions')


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
