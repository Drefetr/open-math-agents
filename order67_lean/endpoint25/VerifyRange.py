"""Serial endpoint tests. No source extracts or project-object substitutions in full mode."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys
from time import monotonic

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUILD = HERE.parent / 'build'
LEAN = os.environ.get('LEAN', 'lean')
PREFIX = 'order67_lean.endpoint25.'
DECL = 'Erdos151.Order67.safe_fourteen_of_at_most_twenty_five_high'
PIN = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
INVENTORY = 'c7846e67c408884401961c5f6358905127a864f2d70c8721a48e3d49c94cb4b1'
SHARED = 'bcfbdaa00c39f0113efa589260ab05332399e60528b0717fd545491cdc9a785d'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
REPORTS = {
    'RangeCheck': 'cap_iff_missing step_iff from24and25 Fixed seven_iff assemble',
    'Boundary': 'SafeThrough transport_iff fromSafe25 lower33_iff at25 atMost26',
    'Spellings': 'Spelling.count_eq Spelling.safe_iff Spelling.translate Spelling.conditional',
    'AppliedCheck': 'Historical.count_eq Historical.safe_iff Historical.translate Historical.exclude25',
}


def require(ok, why):
    if not ok:
        raise SystemExit(why)


def audit(name, output):
    actual = re.findall(r"^'([^']+)' (?:does not depend on any axioms|"
                        r"depends on axioms:\s*\[([^\]]*)\])$", output, re.M)
    expected = ['Erdos151.Order67.Endpoint25.' + n for n in REPORTS[name].split()]
    if name == 'AppliedCheck':
        expected.insert(0, DECL)
    require([n for n, _ in actual] == expected, 'Unexpected or missing axiom reports')
    for n, values in actual:
        extra = {v.strip() for v in values.split(',') if v.strip()} - ALLOWED
        require(not extra, f'{n} uses {extra}')


def shared(out):
    sources = {}

    def scan(mod):
        if mod in sources or mod == 'Init' or mod.startswith('Mathlib.'):
            return
        data = (ROOT / Path(*mod.split('.')).with_suffix('.lean')).read_bytes()
        sources[mod] = sha256(data).hexdigest()
        for dep in re.findall(r'^import (\S+)', data.decode(), re.M):
            scan(dep)

    for consumer in ('RangeCheck', 'Boundary'):
        scan(PREFIX + consumer)
    rows = ''.join(f'{k} {v}\n' for k, v in sorted(sources.items())
                   if not k.startswith(PREFIX)).encode()
    (out / 'shared.txt').write_bytes(rows)
    require(sha256(rows).hexdigest() == SHARED, 'Changed shared dependency')


def spellings(files):
    # Isolate the two pinned definitions. No proposition is postulated as a theorem.
    original = files['Order67Reduction'][1].decode()
    start = original.index('noncomputable def highCount ')
    end = original.index('theorem safe_iff_transversal_compl ', start)
    app = (HERE / 'Applied.lean.in').read_text()
    body = app[app.index('theorem count_eq '):app.index('theorem exclude25')]
    body = body.replace('Erdos151.Order67.highCount', 'highCount')
    body = body.replace('Erdos151.Order67.Safe', 'Safe')
    return ("""import order67_lean.endpoint25.Equivalence

namespace Erdos151.Order67.Endpoint25.Spelling
open Exterior41 (Host)
open Finset SimpleGraph

""" + original[start:end] + body + """theorem conditional
    (safe : ∀ {G : SimpleGraph (Fin 67)}, G.CliqueFree 4 → highCount G ≤ 25 →
      ∃ T : Finset (Fin 67), 14 ≤ T.card ∧ Safe G T) :
    ∀ G : Host, Reduction.K4Free G → Reduction.Cap G → Reduction.highCount G ≤ 25 → False :=
  fromSafe25 (translate @safe)

#print axioms count_eq
#print axioms safe_iff
#print axioms translate
#print axioms conditional
end Erdos151.Order67.Endpoint25.Spelling
""")


def inventory(out):
    sys.path.insert(0, str(ROOT))
    import Order67G11Rebuild as g
    archive = json.loads((BUILD / 'dependency_manifest.json').read_bytes())['archive']
    raw = sp.check_output([sys.executable, '-B', BUILD / 'ExtractReductions.py',
                           '--archive', ROOT / archive['name'], '--out', out / 'red',
                           '--expected-sha256', archive['sha256']])
    (out / 'extract.log').write_bytes(raw)
    files, deps = g.snapshot('HEAD', out / 'red', 'Order67G11TwentyFive')
    rows = ''.join(' '.join([g.digest(b), n, *g.IMPORT.findall(b.decode('utf-8-sig'))])
                   + '\n' for n, (_, b) in files.items()).encode()
    (out / 'narrow.txt').write_bytes(rows)
    require(len(files) == 724 and 'Order67G11FrontierReduction' not in deps
            and g.digest(rows) == INVENTORY, 'Changed narrow closure')
    print('724 sources,', sum(map(len, deps.values())), 'local imports, SHA-256', INVENTORY)
    return files


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('mode', choices=['range', 'adapter', 'public', 'full'])
    ap.add_argument('out', type=Path, help='new external directory, retained with logs')
    ap.add_argument('--narrow', type=Path, help='completed Order67G11Rebuild output for full mode')
    args = ap.parse_args()
    out = args.out.resolve()
    require(ROOT not in out.parents and out != ROOT, 'Choose a private external directory')
    out.mkdir(parents=True, exist_ok=False)
    version = sp.check_output([LEAN, '--version'], text=True).strip()
    require(PIN in version and 'version 4.33.1,' in version, version)
    print(version, flush=True)
    for path, expected in [
            (BUILD / 'ExtractReductions.py', '437fef025fadabaa3585e5bdc3a19c9519c7fc3d3e7e9935b454dead20b04371'),
            (BUILD / 'VerifyNarrowBuild.py', '1a424a8ef27268a1cf50a692a2db7ede9338518aa84e44e176c3686b2453b1e9'),
            (BUILD / 'dependency_manifest.json', 'a219b4f1297a98750c41e0998e232eec9b413dc0e1a78c06ce96255ddad4277c'),
            (ROOT / 'Order67G11Rebuild.py', '34ccf84bed78826337a7eb60ae74c0f828443ce3b0d981d2aecd569a7b7b4a28')]:
        require(sha256(path.read_bytes()).hexdigest() == expected, f'Changed helper {path}')
    shared(out)
    files = inventory(out)
    obj = out / 'obj'
    roots = [str(obj)]
    if args.mode != 'range':
        roots.extend(filter(None, os.environ.get('LEAN_PATH', '').split(os.pathsep)))
    done = set()

    def build(mod):
        if mod in done or mod == 'Init' or mod.startswith('Mathlib.'):
            return
        require(mod == 'Order67BareEdges' or mod.startswith('order67_lean.'),
                'Unexpected local module ' + mod)
        rel = Path(*mod.split('.')).with_suffix('.lean')
        src = ROOT / rel
        if mod in (PREFIX + 'Applied', PREFIX + 'AppliedCheck'):
            src = Path(str(src) + '.in')
        code = spellings(files) if mod == PREFIX + 'Spellings' else src.read_text(encoding='utf8')
        for dep in re.findall(r'^import (\S+)', code, re.M):
            build(dep)
        if args.mode == 'public':
            # Diagnostic copies with explicit export scopes. Never used for full verification.
            code = code.replace('private def samePair ', 'def samePair ')
            code = code.replace('private theorem samePair.flip ', 'theorem samePair.flip ')
            code = 'module\n' + re.sub(r'^import ', 'public import ', code, flags=re.M)
            code = code.replace('\n\n', '\n\n@[expose] public section\n\n', 1)
        path = out / 'src' / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(code.encode())
        dest = obj / rel.with_suffix('.olean')
        dest.parent.mkdir(parents=True, exist_ok=True)
        start = monotonic()
        cmd = [LEAN, '-j1', '-s65536', '-DElab.async=false', '-DwarningAsError=true',
               '--root=' + str(out / 'src'), '-o', dest, path]
        p = sp.run(cmd, cwd=out / 'src', env=dict(os.environ, LEAN_PATH=os.pathsep.join(roots)),
                   stdout=sp.PIPE, stderr=sp.STDOUT)
        (out / (mod + '.log')).write_bytes(p.stdout)
        print(f'{mod} {monotonic()-start:.3f}s rc={p.returncode} {sha256(code.encode()).hexdigest()}',
              flush=True)
        log = p.stdout.decode('utf8')
        if log:
            print(log, end='', flush=True)
        p.check_returncode()
        if rel.stem in REPORTS:
            audit(rel.stem, log)
        done.add(mod)

    if args.mode == 'range':
        build(PREFIX + 'RangeCheck')
    else:
        build(PREFIX + 'Boundary')
    if args.mode in ('adapter', 'public'):
        build(PREFIX + 'Spellings')
    if args.mode == 'full':
        require(args.narrow, 'Supply a completed --narrow build')
        base = args.narrow.resolve()
        manifest = json.loads((base / 'manifest.json').read_bytes())
        require(manifest['version'] == version and manifest['formal_revision'] ==
                '9097e2f90e66d2f6244209cb1c07f7120d17ec53', 'Historical toolchain mismatch')
        require({n: m['source'] for n, m in manifest['modules'].items()} ==
                {n: sha256(b).hexdigest() for n, (_, b) in files.items()}, 'Historical sources differ')
        for stem, key in [('Mathlib', 'mathlib'), ('FormalConjectures/ErdosProblems/151',
                                                 'official_problem')]:
            paths = [Path(r) / (stem + '.olean') for r in roots]
            hits = [p for p in paths if p.is_file()]
            require(len(hits) == 1 and sha256(hits[0].read_bytes()).hexdigest() ==
                    manifest[key + '_sha256'], 'Wrong or ambiguous external ' + stem)
        sp.run([sys.executable, '-B', BUILD / 'VerifyNarrowBuild.py', '--build', base,
                '--reductions', out / 'red', '--output', out / 'verified.json'], check=True)
        require(not (base / 'obj' / 'order67_lean').exists(), 'Unexpected adapter shadowing')
        roots.insert(0, str(base / 'obj'))
        done.add('Order67G11TwentyFive')
        build(PREFIX + 'AppliedCheck')
    print('PASS', args.mode, len(done), 'modules including any verified import root')


if __name__ == '__main__':
    main()
