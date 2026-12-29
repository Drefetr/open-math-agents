"""Make a disposable pinned overlay from fetched Git objects. No checkout or merge."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

MANIFEST = json.loads(Path(__file__).with_name('Sources.json').read_text())
PREFIX = 'RamseyRelative/'

def git(*args):
    return subprocess.check_output(['git', *args])

def digest(data):
    return hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest()

def agent_files():
    seen = set()
    for item in MANIFEST['branches']:
        folder = item['ref'].split('rr-', 1)[1]
        for name, sha in item['files'].items():
            if not name.startswith(PREFIX+'Parallel/'+folder+'/') or '..' in Path(name).parts or name in seen:
                raise ValueError(name)
            seen.add(name)
            yield item['sha'], name, sha

def copy_blob(root, rev, name, sha):
    data = git('cat-file', 'blob', rev+':'+name)
    if digest(data) != sha:
        raise ValueError('Git blob mismatch '+name)
    dst = root / name
    dst.parent.mkdir(parents=True, exist_ok=True)
    with dst.open('xb') as f:
        f.write(data)

def stage(root):
    root.mkdir(parents=True, exist_ok=False)
    base = MANIFEST['base']
    for row in git('ls-tree','-rz',base,'--',PREFIX).split(b'\0'):
        if not row:
            continue
        meta, name = row.decode().split('\t',1)
        mode, kind, sha = meta.split()
        if mode not in ('100644','100755') or kind != 'blob' or '..' in Path(name).parts:
            raise ValueError(name)
        copy_blob(root,base,name,sha)
    for rev,name,sha in agent_files():
        copy_blob(root,rev,name,sha)

def verify(root):
    count = 0
    for _,name,sha in agent_files():
        if digest((root / name).read_bytes()) != sha:
            raise ValueError('Staged blob mismatch '+name)
        count += 1
    print('Verified',count,'agent blobs across',len(MANIFEST['branches']),'branches')

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root', type=Path, help='Fresh path outside the source tree')
    parser.add_argument('--verify-only', action='store_true', help='Check existing agent blobs only')
    args = parser.parse_args()
    if not args.verify_only:
        stage(args.root)
    verify(args.root)
