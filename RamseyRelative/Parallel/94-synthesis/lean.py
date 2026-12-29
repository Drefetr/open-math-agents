"""Build Round 7 in isolated groups and replay their import closures."""
import os
import re
import shutil
import subprocess as sp
import sys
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
    actual = []
    for line in result.stdout.splitlines():
        if line.startswith("'"):
            m = re.fullmatch(r"'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)", line)
            require(m and (not m[2] or set(m[2].split(', ')) <= ALLOWED), line)
            actual.append(m[1])
    require(len(reports) == len(actual) and all(('.'+x).endswith('.'+y)
            for x, y in zip(actual, reports)), name + ' axiom inventory')
    if name == 'Joint94':
        print(result.stdout, end='', flush=True)
    sp.run([bin_dir/'leanchecker','-v',name], cwd=build,check=True,stdout=sp.DEVNULL)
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
    inputs = [f for i in range(78,94) for f in sorted(par.glob(f'{i}-*/*.lean'))]
    require(len(inputs)==33,'participant inventory')
    here = Path(__file__).resolve().parent
    def group(f):
        if f.parent.name=='78-return':
            return 'math'
        return 'four' if f.stem=='Four' else 'main'
    for key in ['math','four','main']:
        with TemporaryDirectory() as temp:
            build = Path(temp)
            os.environ['LEAN_PATH'] = str(build) + (os.pathsep+paths if key=='math' else '')
            subs = [f for f in inputs if group(f)==key]
            old = []
            if key=='main':
                subs.append(here/'Joint94.lean')
                def run(*args):
                    sp.run(args,cwd=build,check=True)
                for f in (par.parent/'DegreeThree/Candidates.lean', par.parent/'Components/Capacity.lean',
                          par/'11-lean/Capacity.patch', par/'11-lean/FiniteCount.lean', par/'11-lean/SevenSites.lean',
                          par/'11-lean/Obstruction.lean', par/'23-lean/Rank.lean', par/'47-lean/Assembly.lean',
                          par/'48-synthesis/Four.lean', (par/'77-synthesis')/'Cut77.lean'):
                    shutil.copyfile(f,build/f.name)
                run('sha256sum','--check','--strict','--quiet',par/'47-lean/Inputs.sha256')
                run('patch','--batch','--fuzz=0','Capacity.lean','-i','Capacity.patch')
                for name in ('59-gap','68-thirteen','69-return'):
                    for f in (par/name).glob('*.lean'):
                        if (build/f.name).exists():
                            raise SystemExit('Module collision '+f.name)
                        shutil.copyfile(f,build/f.name)
                checks = par/'69-return/Inputs.sha256'
                for p in (par/'68-thirteen/Inputs.sha256',checks):
                    run('sha256sum','--check','--strict','--quiet',p)
                old = [Path(x.split()[1]).stem for x in checks.read_text().splitlines()] + ['Audit68','Cut77']
                print('Base',len(old),'modules, source hashes matched',flush=True)
                for mod in old:
                    check_module(mod)
            graph = {}
            for f in subs:
                require(not (build/f.name).exists(),f.name)
                shutil.copyfile(f,build/f.name)
                graph[f.stem] = [d for d in re.findall(r'^import (\S+)',f.read_text(),re.M)
                                 if d.split('.')[0] not in ('Mathlib','Std','Init') and d not in old]
            reports = 0
            for mod in TopologicalSorter(graph).static_order():
                count = len(check_module(mod))
                reports += count
                print(mod,count,'reports',flush=True)
            print('PASS',key,len(graph),'new modules,',reports,'reports and individual checks',flush=True)
            (build/'All94.lean').write_text(''.join('import '+m+'\n' for m in old+list(graph)))
            check_module('All94')
            sp.run([bin_dir/'leanchecker','-v','--fresh','All94'],cwd=build,check=True)
            print('PASS fresh replay',key,flush=True)
    print('PASS all',len(inputs),'participant modules plus Joint94')
