"""Materialize pinned research files in a new directory from a clone with all refs fetched."""
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tarfile


def git(*args):
    return subprocess.check_output(['git', *args])


def export(dst, sha, folder):
    with tarfile.open(fileobj=io.BytesIO(git('archive', sha, '--', folder))) as archive:
        archive.extractall(dst, filter='data')


def overlay(dst, manifest):
    base = manifest['base']
    for item in manifest['branches']:
        sha = item['sha']
        folder = 'RamseyRelative/Parallel/' + item['ref'].split('rr-', 1)[1] + '/'
        git('merge-base', '--is-ancestor', base, sha)
        ahead = int(git('rev-list', '--count', base+'..'+sha))
        actual = git('diff', '--no-renames', '--name-status', base, sha).decode().splitlines()
        if ahead != item['commits'] or sorted(actual) != sorted('A\t'+name for name in item['files']):
            raise ValueError((sha, 'diff or ancestry'))
        if (dst/folder).exists():
            raise ValueError(folder)
        export(dst, sha, folder)
        for name, wanted in item['files'].items():
            if not name.startswith(folder) or '..' in Path(name).parts:
                raise ValueError(name)
            data = (dst/name).read_bytes()
            if hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest() != wanted:
                raise ValueError(name)
        print(sha, folder, ahead, 'commits,', len(item['files']), 'new blobs verified', flush=True)


if __name__ == '__main__':
    out = Path(sys.argv[1]).resolve()
    out.mkdir(parents=True, exist_ok=False)
    current = json.loads(Path(__file__).with_name('Sources.json').read_text())
    export(out, current['base'], 'RamseyRelative')
    prior = json.loads((out/'RamseyRelative/Parallel/12-synthesis/Sources.json').read_text())
    overlay(out, prior)
    overlay(out, json.loads((out/"RamseyRelative/Parallel/24-synthesis/Sources.json").read_text()))
    overlay(out, json.loads((out/"RamseyRelative/Parallel/36-synthesis/Sources.json").read_text()))
    overlay(out, json.loads((out/"RamseyRelative/Parallel/48-synthesis/Sources.json").read_text()))
    for row in current["branches"]:
        parent = current["base"]
        for sha in row["history"]:
            if git("show", "-s", "--format=%P", sha).decode().strip() != parent:
                raise ValueError((sha, "unexpected ancestry"))
            parent = sha
        if parent != row["sha"]:
            raise ValueError((row["ref"], "unexpected tip"))
    overlay(out, current)
