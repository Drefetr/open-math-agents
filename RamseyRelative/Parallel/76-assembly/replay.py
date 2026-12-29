"""Replay 76 in an isolated directory. Run --snapshot after fetching the branches."""
import argparse
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import tarfile
import tempfile
from graphlib import TopologicalSorter

BASE = 'ec36dac83749dea747cebcba658966d24645b8a3'
OLDER = 'ef91ca1297a9101534ebece183f110f9645d2282'
MATH = '0df444a360eaa60ab8c11dca51a86af692955474'
FIXED = {'57-amplify': 'ec96887dc651a428d7398f4a6a75483e5f1ecac2',
         '58-audit': 'd387151802181d2f64e2ba4bb207ea3619ef379e'}
ROUND = '70-partite 71-negative 72-core 73-leaves 74-switches 75-outer'.split()
HERE = Path(__file__).resolve().parent
PREFIX = 'RamseyRelative/Parallel/'


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def git(*args):
    return sp.check_output(['git', '-C', repo, *args], text=True).strip()


def record(name, sha):
    if sha is None:
        return None
    base = OLDER if name in FIXED else BASE
    require(re.fullmatch('[0-9a-f]{40}', sha), 'Invalid commit ID')
    path = PREFIX + name + '/'
    parent, history = base, []
    for line in git('rev-list', '--reverse', '--parents', base + '..' + sha).splitlines():
        commit, *parents = line.split()
        require(parents == [parent], 'Unexpected parent or shallow history at ' + commit)
        changed = git('diff', '--no-renames', '--name-only', parent, commit).splitlines()
        require(all(f.startswith(path) for f in changed), 'Out of scope in ' + commit)
        history.append(commit)
        parent = commit
    require(parent == sha and history, 'Wrong base for ' + name)
    diff = git('diff', '--no-renames', '--name-status', base, sha).splitlines()
    require(diff and all(f.startswith('A\t' + path) for f in diff), 'Unexpected diff in ' + name)
    return dict(base=base, head=sha, history=history, tree=git('rev-parse', sha + ':' + path[:-1]),
                additions=[line[2+len(path):] for line in diff])


def manifest(heads):
    return dict(base=BASE, mathlib=MATH, lean='4.33.1', sources={
        n: record(n, sha) for n, sha in (FIXED | heads).items()})


def stage(root, pins):
    build = root / 'build'
    build.mkdir()
    for n, info in pins['sources'].items():
        if not info:
            print(n, 'absent at snapshot')
            continue
        print(n, info['head'])
        raw = sp.check_output(['git', '-C', repo, 'archive', info['head'] + ':' + PREFIX + n])
        with tarfile.open(fileobj=io.BytesIO(raw)) as tar:
            tar.extractall(root / n, filter='data')
    for folder in [root / n for n in pins['sources']] + [src]:
        for file in sorted(folder.glob('*.lean')):
            require(not (build / file.name).exists(), 'Module collision ' + file.name)
            shutil.copyfile(file, build / file.name)
    return build


def ordered(build, local):
    graph = TopologicalSorter()
    visited = set()

    def visit(m):
        if m in visited:
            return
        visited.add(m)
        code = (build / (m + '.lean')).read_text()
        deps = [d for d in re.findall(r'^(?:public )?import (\S+)', code, re.M)
                if d.split('.')[0] not in ('Mathlib', 'Lean', 'Std', 'Init', 'Batteries')]
        graph.add(m, *deps)
        for d in deps:
            visit(d)

    for m in sorted(local):
        visit(m)
    return list(graph.static_order())


def declarations(source):
    # The assembly uses ordinary, line-leading declarations and named namespaces.
    stack = []
    for line in source.splitlines():
        if line.startswith('namespace '):
            stack.append(line.split()[1])
        elif re.match(r'^(?:noncomputable )?section\b', line):
            stack.append('')
        elif re.match(r'^end\b', line):
            stack.pop()
        match = re.match(r'^(?:@\[.*?\] )?(?:noncomputable )?(?:def|abbrev|theorem|lemma|structure) (\S+)', line)
        if match:
            yield '.'.join([s for s in stack if s] + [match[1]])


def check_reports(code, out):
    checks = re.findall(r'^#check (\S+)$', code, re.M)
    reports = re.findall(r'^#print axioms (\S+)$', code, re.M)
    require(sorted(checks) == sorted(reports), 'Unpaired Lean audit commands')
    seen = []
    for line in out.splitlines():
        if line.startswith("'"):
            m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)", line)
            require(m and (not m[2] or set(m[2].split(', ')) <= {'propext', 'Classical.choice', 'Quot.sound'}),
                    'Unexpected report ' + line)
            seen.append(m[1])
    require(len(seen) == len(reports) and all(('.'+x).endswith('.'+y) for x,y in zip(seen,reports)),
            'Missing or out-of-order axiom reports')
    return seen


def replay(root, build, local, order):
    math = args.mathlib.resolve()
    os.environ.pop('LEAN_PATH', None)
    os.environ.update(LEAN_NUM_THREADS='2', LC_ALL='C')
    require(sp.check_output(['git', 'rev-parse', 'HEAD'], cwd=math, text=True).strip() == MATH, 'Wrong mathlib')
    sp.run(['git', 'diff', '--exit-code', 'HEAD', '--'], cwd=math, check=True)
    paths = sp.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=math, text=True).strip()
    bin_dir = Path(sp.check_output(['lean', '--print-prefix'], cwd=math, text=True).strip()) / 'bin'
    version = sp.check_output([bin_dir / 'lean', '--version'], text=True).strip()
    print(version + '\nmathlib', MATH, flush=True)
    require('version 4.33.1,' in version, 'Wrong Lean version')
    if not args.integration_only:
        sp.run(['bash', root / '58-audit/check-lean.sh', math], check=True)
    os.environ['LEAN_PATH'] = str(build) + ':' + paths
    public, seen = set(), set()
    for m in order:
        print('checking', m, flush=True)
        code = (build / (m + '.lean')).read_text()
        commands = re.sub(r'/-.*?-/|--[^\n]*', '', code, flags=re.S)
        require(not re.search(r'\b(?:sorry|admit|native_decide|axiom)\b', commands), 'Check source ' + m)
        run = sp.run([bin_dir / 'lean', '-j2', '-DwarningAsError=true', '-o', m+'.olean', m+'.lean'],
                     cwd=build, stdout=sp.PIPE, text=True)
        print(run.stdout, end='', flush=True)
        run.check_returncode()
        if m in local:
            public.update(declarations(code))
            seen.update(check_reports(code, run.stdout))
            sp.run([bin_dir / 'leanchecker', '-v', m], cwd=build, check=True)
    require(public and public <= seen, 'Missing declarations ' + str(public - seen))
    print(len(public), 'public declarations covered,', len(seen), 'distinct axiom reports checked', flush=True)
    sp.run([bin_dir / 'leanchecker', '-v', '--fresh', 'Audit76'], cwd=build, check=True)
    print('Kernel replay passed')


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('mathlib', nargs='?', type=Path)
parser.add_argument('--src', type=Path, default=HERE)
parser.add_argument('--pins', type=Path, default=HERE / 'Pins.json')
parser.add_argument('--snapshot', action='store_true', help='write pin JSON from fetched origin refs to stdout')
parser.add_argument('--plan', action='store_true', help='verify pins and stage sources without running Lean')
parser.add_argument('--integration-only', action='store_true', help='omit the separate check-lean.sh run')
args = parser.parse_args()
src = args.src.resolve()
repo = sp.check_output(['git', '-C', src, 'rev-parse', '--show-toplevel'], text=True).strip()
if args.snapshot:
    refs = dict(line.split() for line in git('for-each-ref', '--format=%(refname) %(objectname)',
                                            'refs/remotes/origin/research/rr-*').splitlines())
    print(json.dumps(manifest({n: refs.get('refs/remotes/origin/research/rr-' + n) for n in ROUND}), indent=2))
else:
    pins = json.loads(args.pins.read_text())
    require(pins == manifest({n: pins['sources'][n] and pins['sources'][n]['head'] for n in ROUND}),
            'Pin metadata mismatch')
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        build = stage(root, pins)
        local = {file.stem for file in src.glob('*.lean')}
        order = ordered(build, local)
        print('Build order:', *order)
        if not args.plan:
            require(args.mathlib and 'Audit76' in local, 'Provide MATHLIB and an Audit76 entry point')
            replay(root, build, local, order)
