"""Fresh replay of 109 using the 94 overlay and its precise local import closure."""
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
from graphlib import TopologicalSorter

HERE = Path(__file__).resolve().parent
MATH = '0df444a360eaa60ab8c11dca51a86af692955474'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def require(check, message):
    if not check:
        raise SystemExit(message)


def compile_module(name, local=False):
    path = build / (name + '.lean')
    src = path.read_text()
    code = re.sub(r'/-.*?-/|--[^\n]*', '', src, flags=re.S)
    require(not re.search(r'\b(sorry|admit|axiom|sorryAx|native_decide)\b', code), name)
    result = sp.run([bin_dir/'lean', '-j2', '-DwarningAsError=true',
                     '-o', name + '.olean', path.name], cwd=build,
                    stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
    require(result.returncode == 0, name + '\n' + result.stdout)
    reports = re.findall(r'^#print axioms (\S+)$', src, re.M)
    if local:
        decls = re.findall(r'^(?:theorem|lemma) (\S+)', code, re.M)
        checks = re.findall(r'^#check (\S+)$', code, re.M)
        require(decls == checks == reports, (name, decls, checks, reports))
        print(result.stdout, end='', flush=True)
    actual = []
    for line in result.stdout.splitlines():
        if line.startswith("'"):
            m = re.fullmatch(r"'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)", line)
            require(m and (not m[2] or set(m[2].split(', ')) <= ALLOWED), line)
            actual.append(m[1])
    require(len(actual) == len(reports) and all(('.'+x).endswith('.'+y)
            for x, y in zip(actual, reports)), name + ' axiom inventory')
    sp.run([bin_dir/'leanchecker', '-v', name], cwd=build, check=True, stdout=sp.DEVNULL)
    return len(actual)


def stage():
    # The 48 Four is required by Audit69. No files from 91 are staged here.
    sources = [par.parent/'DegreeThree/Candidates.lean', par.parent/'Components/Capacity.lean',
               par/'11-lean/Capacity.patch', par/'11-lean/FiniteCount.lean',
               par/'11-lean/SevenSites.lean', par/'11-lean/Obstruction.lean',
               par/'23-lean/Rank.lean', par/'47-lean/Assembly.lean', par/'48-synthesis/Four.lean',
               par/'78-return/Return.lean', par/'78-return/Ordered.lean',
               par/'79-tips/Tips79.lean', par/'93-twostep/Shared93.lean']
    for folder in ('59-gap', '68-thirteen', '69-return'):
        sources.extend((par/folder).glob('*.lean'))
    for path in sources:
        require(not (build/path.name).exists(), path)
        shutil.copyfile(path, build/path.name)

    def hashes(path):
        sp.run(['sha256sum', '--check', '--strict', '--quiet', path], cwd=build, check=True)
    hashes(par/'47-lean/Inputs.sha256')
    sp.run(['patch', '--batch', '--fuzz=0', 'Capacity.lean', '-i', 'Capacity.patch'],
           cwd=build, check=True)
    hashes(par/'68-thirteen/Inputs.sha256')
    hashes(par/'69-return/Inputs.sha256')
    hashes(HERE/'Inputs.sha256')
    names = [Path(x.split()[1]).stem for x in (HERE/'Inputs.sha256').read_text().splitlines()]
    require(len(set(names)) == len(names) == 46, 'dependency inventory')
    for path in build.glob('*.lean'):
        if path.stem not in names:
            path.unlink()
    return names


if __name__ == '__main__':
    par, math = (Path(x).resolve() for x in sys.argv[1:])
    os.environ.pop('LEAN_PATH', None)
    os.environ.update(LC_ALL='C', LEAN_NUM_THREADS='2')
    require(sp.check_output(['git', 'rev-parse', 'HEAD'], cwd=math, text=True).strip() == MATH,
            'wrong mathlib')
    sp.run(['git', 'diff', '--exit-code', 'HEAD', '--'], cwd=math, check=True)
    bin_dir = Path(sp.check_output(['lean', '--print-prefix'], cwd=math, text=True).strip())/'bin'
    ver = sp.check_output([bin_dir/'lean', '--version'], text=True).strip()
    require('version 4.33.1,' in ver and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in ver, ver)
    print(ver + '\nmathlib', MATH, flush=True)
    with TemporaryDirectory() as tmp:
        build = Path(tmp)
        os.environ['LEAN_PATH'] = tmp
        old = stage()
        print('Pinned modules', len(old), 'hashes matched', flush=True)
        for name in old:
            compile_module(name)
        print('PASS dependencies and individual replays', len(old), flush=True)
        graph = {}
        for src in sorted(HERE.glob('*.lean')):
            require(src.stem not in old, src.name)
            shutil.copyfile(src, build/src.name)
            graph[src.stem] = [n for n in re.findall(r'^import (\S+)', src.read_text(), re.M)
                               if n not in old]
        modules = list(TopologicalSorter(graph).static_order())
        total = 0
        for name in modules:
            total += compile_module(name, True)
            print('PASS', name, flush=True)
        print('PASS local modules', len(modules), 'axiom reports', total, flush=True)
        (build/'All109.lean').write_text(''.join('import '+n+'\n' for n in old + modules))
        compile_module('All109')
        sp.run([bin_dir/'leanchecker', '-v', '--fresh', 'All109'], cwd=build, check=True)
        print('PASS fresh replay All109')
