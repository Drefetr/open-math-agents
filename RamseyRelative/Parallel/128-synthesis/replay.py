"""Run after stage.py. Arguments: staged root, verified Return.lean, new log directory."""
import hashlib, os, re, sys, subprocess as sp
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

root, ret, logs = (Path(p).resolve() for p in sys.argv[1:])
logs.mkdir()
par = root/'RamseyRelative/Parallel'
joint = par.parent/'JointRepair'
env = dict(os.environ, PYTHONHASHSEED='0', PYTHONUTF8='1', PYTHONPATH=str(joint),
           LEAN_NUM_THREADS='2', LEAN_PATH=str(logs))
env.pop('PYTHONOPTIMIZE', None)


def run(name, cwd, *args):
    with (logs/(name+'.txt')).open('wb') as out:
        code = sp.call(args,cwd=cwd,env=env,stdout=out,stderr=sp.STDOUT)
    print(name, code, flush=True)
    if code:
        raise RuntimeError(name)


def reports(text):
    text = re.sub(r',\s*\n\s*', ', ', text)
    return [line for line in text.splitlines() if 'depends on axioms' in line or
            'does not depend on any axioms' in line]


def audit(logs, joint, par, mods):
    groups = [(mods[:8], joint/'Checks.txt'),
              (mods[:2]+mods[8:10], par/'126-tworeturn/replay.log'),
              (mods[:7]+mods[10:22], par/'127-closure/Replay.txt')]
    def results(group):
        return [line for m in group for line in reports((logs/(m+'.txt')).read_text(encoding='utf8'))]
    for group, path in groups:
        if results(group) != reports(path.read_text(encoding='utf8')):
            raise ValueError(str(path))
    lines = results(mods)
    for line in lines:
        if 'depends on axioms' in line:
            names = line.split('[')[-1].rstrip(']').split(', ')
            if not set(names) <= {'propext', 'Classical.choice', 'Quot.sound'}:
                raise ValueError(line)
    text = '\n'.join(lines)+'\n'
    (logs/'Lean.txt').write_text(text, encoding='utf8')
    if text != Path(__file__).with_name('Lean.txt').read_text(encoding='utf8'):
        raise ValueError('axiom reports')
    print(len(lines), 'axiom reports checked')


def lean():
    data = ret.read_bytes()
    if hashlib.sha256(data).hexdigest() != '2652cfd6b54ea034b8f9b4c5f4fe636f0065bef8f2f4e9a4ac7a550ec652dc93':
        raise ValueError('78 Return')
    (logs/'Return.lean').write_bytes(data)
    for folder in (joint, par/'126-tworeturn', par/'127-closure', Path(__file__).resolve().parent):
        for src in folder.glob('*.lean'):
            (logs/src.name).write_bytes(src.read_bytes())
    run('version',logs,'lean','--version')
    if b'version 4.33.1,' not in (logs/'version.txt').read_bytes():
        raise ValueError('Lean version')
    mods = ('Return JointRepair Fifteen SixRoots Cycle SplitSites Twenty Guard TwoReturn PaidRows '
            'Closure Transfer Ambient Budget Sites Rows Crossings MixedRows SplitGuard BareContact FiveTips Exceptional Bridge128 Audit128').split()
    for m in mods:
        run(m,logs,'lean','-DwarningAsError=true','-o',m+'.olean',m+'.lean')
    audit(logs, joint, par, mods)
    def kernel(m):
        run('kernel-'+m,logs,'leanchecker','-v','--fresh',m)
        msg = (logs/('kernel-'+m+'.txt')).read_text(encoding='utf8')
        if 'replaying '+m+' with --fresh' not in msg:
            raise ValueError('kernel '+m)
    with ThreadPoolExecutor(4) as checkers:
        list(checkers.map(kernel, mods[6:]))


def control(src):
    run(src.parent.name.split('-')[0]+'-'+src.stem,src.parent,sys.executable,'-B',str(src))


scripts = [joint/(n+'.py') for n in 'minority check private witnesses bare mixed guard paths'.split()]
for i in range(112,126):
    scripts.extend(sorted(next(par.glob(str(i)+'-*')).glob('*.py')))
with ThreadPoolExecutor(5) as pool:
    jobs = ([] if ret.name == 'controls-only' else [pool.submit(lean)]) + [pool.submit(control,p) for p in scripts]
    for job in jobs:
        job.result()

def read(name):
    return (logs/(name+'.txt')).read_text(encoding='utf8')

base = ''.join(read('JointRepair-'+p.stem) for p in scripts[:8])
if not (joint/'Checks.txt').read_text(encoding='utf8').endswith(base):
    raise ValueError('JointRepair controls')
controls = ''.join('## '+p.parent.name+'/'+p.name+'\n'+read(p.parent.name.split('-')[0]+'-'+p.stem) for p in scripts)
(logs/'Controls.txt').write_text(controls, encoding='utf8')
if controls != (Path(__file__).with_name('Controls.txt')).read_text(encoding='utf8'):
    raise ValueError('control transcript')
print('PASS',len(scripts),'scripts')
