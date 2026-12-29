"""Check the Std chain, both Round 6 audits and the synthesis module."""
from pathlib import Path
import os
import re
import shutil
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
par = Path(sys.argv[1]).resolve()
os.environ.update(LEAN_NUM_THREADS='2', ELAN_TOOLCHAIN='leanprover/lean4:v4.33.1')
ver = sp.check_output(['lean','--version'],text=True).strip()
print(ver, flush=True)
if 'version 4.33.1,' not in ver or '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' not in ver:
    raise SystemExit('Wrong Lean version')
checker = Path(sp.check_output(['lean','--print-prefix'],text=True).strip())/'bin/leanchecker'
with tempfile.TemporaryDirectory() as tmp:
    dst = Path(tmp)
    os.environ['LEAN_PATH'] = str(dst)
    def run(*args):
        sp.run(args,cwd=dst,check=True)
    for f in (par.parent/'DegreeThree/Candidates.lean', par.parent/'Components/Capacity.lean',
              par/'11-lean/Capacity.patch', par/'11-lean/FiniteCount.lean', par/'11-lean/SevenSites.lean',
              par/'11-lean/Obstruction.lean', par/'23-lean/Rank.lean', par/'47-lean/Assembly.lean',
              par/'48-synthesis/Four.lean', HERE/'Cut77.lean'):
        shutil.copyfile(f,dst/f.name)
    run('sha256sum','--check','--strict','--quiet',par/'47-lean/Inputs.sha256')
    run('patch','--batch','--fuzz=0','Capacity.lean','-i','Capacity.patch')
    for name in ('59-gap','68-thirteen','69-return'):
        for f in (par/name).glob('*.lean'):
            if (dst/f.name).exists():
                raise SystemExit('Module collision '+f.name)
            shutil.copyfile(f,dst/f.name)
    checks = par/'69-return/Inputs.sha256'
    for p in (par/'68-thirteen/Inputs.sha256',checks):
        run('sha256sum','--check','--strict','--quiet',p)
    mods = [Path(x.split()[1]).stem for x in checks.read_text().splitlines()] + ['Audit68','Cut77']
    print('PASS input hashes. Compiling',len(mods),'modules',flush=True)
    count = 0
    for m in mods:
        source = (dst/(m+'.lean')).read_text()
        if re.search(r'\b(sorry|admit|sorryAx|axiom|native_decide)\b',source):
            raise SystemExit(m+' source check')
        log = sp.check_output(['lean','-j2','-DwarningAsError=true','-o',m+'.olean',m+'.lean'],
                              cwd=dst,text=True)
        print('PASS',m,flush=True)
        if m not in ('Audit68','Audit69','Cut77'):
            continue
        print(log,end='')
        expected = re.findall(r'^#print axioms (\S+)',source,re.M)
        seen = []
        for line in log.splitlines():
            if not line.startswith("'"):
                continue
            match = re.fullmatch(r"'Erdos151.RamseyRelative.Gap\.([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)",line)
            if not match or (match[2] and set(match[2].split(', '))-{'propext','Quot.sound','Classical.choice'}):
                raise SystemExit(line)
            seen.append(match[1])
        if not expected or seen!=expected or expected!=re.findall(r'^#check (\S+)',source,re.M):
            raise SystemExit(m+' axiom audit')
        count += len(seen)
    print('PASS',count,'synthesis and Round 6 axiom reports',flush=True)
    for m in mods:
        run(checker,'-v',m)
    run(checker,'-v','--fresh','Cut77')
    print('PASS individual checks and fresh joint Std replay')
