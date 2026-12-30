"""Verify Round 9 against JointRepair. Never merge a branch."""
import argparse
import hashlib
import sys
import json
from pathlib import Path
import subprocess as sp


HERE = Path(__file__).resolve().parent
PREFIX = 'RamseyRelative/Parallel/'
BASE = '6c673c32fa0c636a110600bbd9a2e112e86d5bea'
BASE_TREE = 'c38886ba1f09be7e3548ca10433c69ad3e33b164'
NAMES = ['112-simultaneous', '113-adaptive', '114-tips', '115-hub', '116-witness', '117-twosites', '118-shared', '119-rank', '120-domains', '121-fewtips', '122-obstruction', '123-selection', '124-crossing', '125-gains', '126-tworeturn', '127-closure']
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
        raw = git('diff-tree','-r','--raw','--no-abbrev','--no-renames',parent,sha).decode()
        for change in raw.splitlines():
            info, path = change.split('\t')
            old, mode, _, _, status = info.split()
            require(path.startswith(folder) and status in ('A','M') and
                    old in (':000000',':100644',':100755') and mode in ('100644','100755'),
                    ('individual diff',sha,change))
        history.append(dict(sha=sha,parent=parent,changes=raw.splitlines()))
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
    if sys.platform != 'win32':
        require(bool(path.stat().st_mode & 0o100)==(mode=='100755'), ('mode',path))


def extract(path, mode, sha):
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('xb') as f:
        f.write(git('cat-file','blob',sha))
    path.chmod(0o755 if mode=='100755' else 0o644)
    verify(path,mode,sha)


def stage(out):
    pins = json.loads((HERE/'Sources.json').read_text())
    require((pins['repo'],pins['base'],pins['tree'])==(REPO,BASE,BASE_TREE), 'pin')
    require(git('rev-parse',BASE+':').decode().strip()==BASE_TREE, 'base tree')
    out.mkdir(parents=True,exist_ok=False)
    for line in git('ls-tree','-r',BASE,'--','RamseyRelative/JointRepair/',PREFIX+'111-synthesis/').decode().splitlines():
        meta, file = line.split('\t')
        mode, kind, sha = meta.split()
        require(kind=='blob',file)
        extract(out/file,mode,sha)
    total, commits = 0, 0
    for name, row in zip(NAMES,pins['branches'],strict=True):
        pin = row['sha']
        require(row==record(name,pin), ('record',name))
        where = out/PREFIX/name
        where.mkdir(exist_ok=False)
        files = row['files']
        for file, (mode, sha) in files.items():
            extract(out/file,mode,sha)
        total += len(files)
        commits += row['commits']
        print(pin,name,row['commits'],'commits',len(files),'files verified',flush=True)
    print('Round 9:',len(NAMES),'heads',commits,'commits',total,'additions')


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
