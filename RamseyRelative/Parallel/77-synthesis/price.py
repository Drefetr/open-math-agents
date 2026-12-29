"""Compile all price and supplement modules and replay their joint import closure."""
import os
import re
import shutil
import subprocess as sp
import sys
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
from pathlib import Path
from tempfile import TemporaryDirectory

MATH = '0df444a360eaa60ab8c11dca51a86af692955474'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def check_module(name):
    src = (build / (name + '.lean')).read_text()
    cmds = re.sub(r'/-.*?-/|--[^\n]*', '', src, flags=re.S)
    require(not re.search(r'\b(sorry|admit|axiom|sorryAx|native_decide)\b', cmds), name)
    result = sp.run([bin_dir/'lean', '-j2', '-DwarningAsError=true',
                     '-o', name + '.olean', name + '.lean'], cwd=build,
                    stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
    require(result.returncode == 0, name + '\n' + result.stdout)
    reports = re.findall(r'^#print axioms (\S+)$', src, re.M)
    if name.startswith('Audit') and name != 'Audit58':
        checks = re.findall(r'^#check (\S+)$', src, re.M)
        require(checks and sorted(checks) == sorted(reports), name + ' check inventory')
    actual = []
    for line in result.stdout.splitlines():
        if line.startswith("'"):
            m = re.fullmatch(r"'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)", line)
            require(m and (not m[2] or set(m[2].split(', ')) <= ALLOWED), line)
            actual.append(m[1])
    require(len(reports) == len(actual) and all(('.'+x).endswith('.'+y)
            for x, y in zip(actual, reports)), name + ' axiom inventory')
    if name == 'Audit77':
        print(result.stdout, end='', flush=True)
    return actual


if __name__ == '__main__':
    par, math = (Path(x).resolve() for x in sys.argv[1:])
    os.environ.pop('LEAN_PATH', None)
    os.environ.update(LC_ALL='C', LEAN_NUM_THREADS='2')
    require(sp.check_output(['git','rev-parse','HEAD'], cwd=math, text=True).strip() == MATH, 'Wrong mathlib')
    sp.run(['git','diff','--exit-code','HEAD','--'], cwd=math, check=True)
    paths = sp.check_output(['lake','env','printenv','LEAN_PATH'], cwd=math, text=True).strip()
    bin_dir = Path(sp.check_output(['lean','--print-prefix'], cwd=math, text=True).strip())/'bin'
    ver = sp.check_output([bin_dir/'lean','--version'], text=True).strip()
    require('version 4.33.1,' in ver and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in ver, ver)
    print(ver + '\nmathlib', MATH, flush=True)
    with TemporaryDirectory() as temp:
        build = Path(temp)
        os.environ['LEAN_PATH'] = str(build) + os.pathsep + paths
        graph = {}
        for i in [58, *range(70,78)]:
            if i == 77:
                folder = Path(__file__).resolve().parent
            else:
                folder, = par.glob(str(i)+'-*')
            for f in sorted(folder.glob('*.lean')):
                if f.name == 'Cut77.lean':
                    continue
                require(f.stem not in graph, f.name)
                shutil.copyfile(f, build/f.name)
                graph[f.stem] = [d for d in re.findall(r'^(?:public )?import (\S+)', f.read_text(), re.M)
                                 if d.split('.')[0] not in ('Mathlib','Lean','Std','Init','Batteries')]
        tops = sorted(set(graph) - {x for deps in graph.values() for x in deps})
        require(tops == ['Audit77'], 'Unexpected top modules '+str(tops))
        print('Joint imports', *tops, flush=True)
        ts = TopologicalSorter(graph)
        ts.prepare()
        counts = {}
        with ThreadPoolExecutor(max_workers=2) as pool:
            while ts.is_active():
                batch = sorted(ts.get_ready())
                for name, report in zip(batch, pool.map(check_module, batch)):
                    counts[name] = len(report)
                    print(name, len(report), flush=True)
                    ts.done(name)
        print('PASS', len(graph), 'sources,', sum(counts.values()), 'axiom reports', flush=True)
        sp.run([bin_dir/'leanchecker','-v','--fresh','Audit77'], cwd=build, check=True)
        print('PASS fresh joint kernel replay')
