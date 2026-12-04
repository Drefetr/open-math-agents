"""Reproduce and verify the 778 q=10..14 incidence certificates at e571622.

This records and checks formula/proof identity. It does not formalize the written
graph-to-formula reduction, the predecessor packing inputs, or excluded cases.
Only `verify` replays proofs; `inspect` is an integrity/coverage check.
"""

from __future__ import annotations

import argparse
import ast
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone
import gzip
import hashlib
import importlib
import importlib.metadata
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
import types


BASE_COMMIT = 'e571622c506979b9f7a4736a5a1ded5c94a5e06a'
LEAN_COMMIT = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
SCHEMA = 'erdos151-seven-spoke-certificates-v1'
GENERATOR = 'Order67FourteenHighDegreeNineTenSevenSpokes.py'
CHECKER = 'Order67FourSevenSpokeLRAT.lean'
COUNTS = {10: 77, 11: 110, 12: 162, 13: 33, 14: 7}
GENERATOR_HASHES = {
    'Order67FourteenHighDegreeNineFourSevenSpokes.py': '35284f7c435f902af3e8dde0899d4ba6c6f63a3a77dfc17f859d78a3b7a4653e',
    'Order67FourteenHighDegreeNineFiveSevenSpokes.py': 'f8884cfc8b2dcb0290f5268d9e1686d49f30b728467c18650a0d3caea499f94e',
    GENERATOR: '04181b962450c5848bfca815dbcf76db4aa4f8c17cc0ab53450013c1a726d684',
}
ASSUMPTIONS = {
    'order': 67, 'high_vertices': 14, 'ordinary_independence': 12,
    'maximum_bare_degree': 9, 'eight_spoke_highs': 0,
    'marked_type': [9, 7], 'total_low_vertices': 53,
    'claim': 'UNSAT of the specified incidence formulas, conditional on the written graph reduction',
    'graph_theorem_formally_proved_by_this_package': False,
}
OBLIGATIONS = [
    {'id': 'predecessors', 'status': 'assumed-written-input',
     'description': 'Predecessor packing, Ramsey and terminal-catalogue inputs; their application to actual graphs is not certified here.'},
    {'id': 'graph-encoding', 'status': 'written-not-end-to-end-formalized',
     'description': 'Actual counterexample gives one enumerated marked graph and satisfies every exported clause, including symmetry normalization, terminal ranks, purity/low goodness and witness conditions.'},
    {'id': 'exclusive-reserve', 'status': 'written-with-supporting-Lean-lemmas',
     'description': 'Reserve one distinct exclusive retained low per mark, preserving required witnesses and leaving at most 53-q physical lows.'},
    {'id': 'ten-four-outside-seven-spoke', 'status': 'analytically-excluded',
     'description': 'For q=10 with a twelve, four outside seven-spoke highs are excluded by the shared-low pair count; mixed formulas assume at most three.'},
    {'id': 'thirteen-components', 'status': 'analytically-excluded',
     'description': 'For q=13 an isolated mark cannot get two distinct outside neighbors; a two-vertex path forces a bare triangle. These component types are omitted.'},
    {'id': 'fourteen-components', 'status': 'analytically-excluded',
     'description': 'For q=14 there are no outside highs, so every marked vertex has degree two; only cycles of length at least four are retained.'},
    {'id': 'other-counts', 'status': 'outside-package-scope',
     'description': 'Counts q=1..9 and the eight-spoke exclusions are separate manuscript arguments/replays; this package does not certify them.'},
]


class VerificationError(ValueError):
    """A missing, altered, or insufficient certificate package."""


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def utc_now():
    return datetime.now(timezone.utc).isoformat()


def sha256(path):
    digest = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b''):
            digest.update(chunk)
    return digest.hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=True).encode()


def atomic_json(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + '.tmp')
    temporary.write_text(json.dumps(value, sort_keys=True, indent=2) + '\n')
    temporary.replace(path)


def safe_file(root, relative):
    relative = Path(relative)
    require(not relative.is_absolute() and '..' not in relative.parts, f'Unsafe artifact path: {relative}')
    result = Path(root) / relative
    require(not result.is_symlink(), f'Symlink artifact rejected: {relative}')
    require(result.is_file(), f'Missing artifact: {relative}')
    require(result.resolve().is_relative_to(Path(root).resolve()), f'Artifact escapes package: {relative}')
    return result


def file_info(root, path):
    path = Path(path)
    return {'path': path.relative_to(root).as_posix(), 'sha256': sha256(path), 'bytes': path.stat().st_size}


def validate_file(root, info):
    require(isinstance(info, dict) and {'path', 'sha256', 'bytes'} <= info.keys(), 'Malformed artifact record')
    path = safe_file(root, info['path'])
    require(path.stat().st_size == info['bytes'], f'Size mismatch: {info["path"]}')
    require(sha256(path) == info['sha256'], f'SHA-256 mismatch: {info["path"]}')
    return path


def compress_artifact(root, path):
    """Store both compressed transport identity and exact solver-input identity."""
    original = file_info(root, path)
    packed = path.with_suffix(path.suffix + '.gz')
    with path.open('rb') as source, packed.open('wb') as target:
        with gzip.GzipFile(filename='', mode='wb', fileobj=target, mtime=0, compresslevel=1) as stream:
            shutil.copyfileobj(source, stream)
    result = {**file_info(root, packed), 'compression': 'gzip',
              'uncompressed_sha256': original['sha256'], 'uncompressed_bytes': original['bytes']}
    path.unlink()
    return result


def materialize_artifact(root, info, destination):
    packed = validate_file(root, info)
    require(info.get('compression') == 'gzip', 'Unknown artifact compression')
    digest, size = hashlib.sha256(), 0
    with gzip.open(packed, 'rb') as source, destination.open('wb') as target:
        for chunk in iter(lambda: source.read(1024 * 1024), b''):
            size += len(chunk)
            require(size <= info['uncompressed_bytes'], f'Expanded artifact exceeds recorded size: {info["path"]}')
            digest.update(chunk)
            target.write(chunk)
    require(size == info['uncompressed_bytes'], f'Expanded artifact size mismatch: {info["path"]}')
    require(digest.hexdigest() == info['uncompressed_sha256'], f'Uncompressed SHA-256 mismatch: {info["path"]}')
    return destination


def component_geometries(order):
    """Independent stdlib reconstruction of the generator's ordered component list."""
    kinds = sorted([(size, False) for size in range(1, order + 1)] +
                   [(size, True) for size in range(4, order + 1)])

    def partitions(remaining, start):
        if not remaining:
            yield ()
            return
        for index in range(start, len(kinds)):
            size, cycle = kinds[index]
            if size > remaining:
                break
            for rest in partitions(remaining - size, index):
                yield ((size, cycle), *rest)

    for parts in partitions(order, 0):
        if order == 13 and any(size <= 2 for size, _ in parts):
            continue
        if order == 14 and any(not cycle for _, cycle in parts):
            continue
        edges, start = [], 0
        for size, cycle in parts:
            edges.extend((x, x + 1) for x in range(start, start + size - 1))
            if cycle:
                edges.append((start, start + size - 1))
            start += size
        yield parts, tuple(sorted(edges))


def expected_profiles(marks):
    require(marks and marks == sorted(set(marks)) and all(q in COUNTS for q in marks), 'Invalid or duplicate marked-count selection')
    profiles = []
    for q in marks:
        geometries = list(component_geometries(q))
        require(len(geometries) == COUNTS[q], f'Geometry coverage mismatch for q={q}')
        for index, (parts, edges) in enumerate(geometries):
            for kind in ('eleven', 'mixed'):
                stem = f'{kind}-{index:02}'
                profiles.append({
                    'id': f'r{q}/{stem}', 'marks': q, 'kind': kind, 'stem': stem,
                    'geometry_index': index, 'components': [[n, cycle] for n, cycle in parts],
                    'marked_edges': [list(edge) for edge in edges],
                    'terminal_high_widths': [6] if kind == 'eleven' else [6, 7, 8],
                    'contains_twelve': kind == 'mixed', 'reserved_lows_per_mark': 1,
                    'physical_low_limit_if_full': 53 - q,
                })
    return profiles


def source_closure(root):
    """Follow repository-local Python imports transitively, plus the checker/tool."""
    pending = [GENERATOR, Path(__file__).name, CHECKER]
    found = set()
    while pending:
        name = pending.pop()
        if name in found:
            continue
        require((root / name).is_file(), f'Missing source dependency: {name}')
        found.add(name)
        if not name.endswith('.py'):
            continue
        for node in ast.walk(ast.parse((root / name).read_text())):
            modules = []
            if isinstance(node, ast.Import):
                modules = [item.name for item in node.names]
            elif isinstance(node, ast.ImportFrom) and node.module:
                modules = [node.module]
            for module in modules:
                candidate = module.replace('.', '/') + '.py'
                if (root / candidate).is_file():
                    pending.append(candidate)
    return sorted(found)


def runtime_python():
    distributions = {}
    for name in ('python-sat', 'six'):
        distribution = importlib.metadata.distribution(name)
        files = []
        for item in sorted(distribution.files or [], key=str):
            path = distribution.locate_file(item)
            if path.is_file() and path.suffix != '.pyc' and '__pycache__' not in path.parts:
                files.append([str(item), sha256(path)])
        distributions[name] = {'version': distribution.version,
                               'installed_files_sha256': hashlib.sha256(canonical(files)).hexdigest()}
    return {'version': platform.python_version(), 'implementation': platform.python_implementation(),
            'executable': str(Path(sys.executable).resolve()),
            'executable_sha256': sha256(Path(sys.executable).resolve()), 'distributions': distributions}


def runtime_versions(identity):
    # Paths and build hashes are provenance. Exact regenerated CNF hashes decide
    # reproducibility even when the same pinned versions are installed elsewhere.
    return {'version': identity['version'], 'implementation': identity['implementation'],
            'distributions': {name: item['version'] for name, item in identity['distributions'].items()}}


def binary_identity(path, version_args=('--version',)):
    resolved = Path(shutil.which(str(path)) or path).resolve()
    require(resolved.is_file(), f'Missing executable: {path}')
    result = subprocess.run([str(resolved), *version_args], capture_output=True, text=True, timeout=30)
    require(result.returncode == 0, f'Cannot determine executable version: {resolved}')
    return {'path': str(resolved), 'sha256': sha256(resolved),
            'version_command': [str(resolved), *version_args],
            'version': (result.stdout + result.stderr).strip()}


def require_pinned_lean(identity):
    require(identity['version'].startswith('Lean (version 4.33.1,') and
            f'commit {LEAN_COMMIT},' in identity['version'],
            'Expected official Lean 4.33.1 at commit ' + LEAN_COMMIT)


def validate_trusted_checker_source(output):
    trusted = Path(__file__).resolve().parent / CHECKER
    require(sha256(output / 'sources' / CHECKER) == sha256(trusted),
            'Packaged checker source differs from the trusted runner checkout')
    return trusted


def run_logged(command, log, timeout=None):
    log.parent.mkdir(parents=True, exist_ok=True)
    started = time.monotonic()
    with log.open('wb') as output:
        result = subprocess.run(command, stdout=output, stderr=subprocess.STDOUT, timeout=timeout)
    return {'command': list(map(str, command)), 'exit_code': result.returncode,
            'elapsed_seconds': round(time.monotonic() - started, 6)}


def load_generator(root):
    source_bytes = {}
    for filename in GENERATOR_HASHES:
        checked_bytes = (root / filename).read_bytes()
        require(hashlib.sha256(checked_bytes).hexdigest() == GENERATOR_HASHES[filename], f'Generator is not pinned e571622 source: {filename}')
        source_bytes[filename] = checked_bytes
        sys.modules.pop(Path(filename).stem, None)
    # The pinned order is topological: Four -> Five -> Ten. Compile the exact
    # checked bytes ourselves so importlib cannot substitute a timestamp-valid
    # bytecode cache from an untrusted downloaded package.
    for filename in GENERATOR_HASHES:
        name = Path(filename).stem
        module = types.ModuleType(name)
        module.__file__ = str(root / filename)
        sys.modules[name] = module
        exec(compile(source_bytes[filename], module.__file__, 'exec', dont_inherit=True, optimize=0), module.__dict__)
    return sys.modules[Path(GENERATOR).stem]


def build_instance(generator, spec, mode):
    return generator.incidence(spec['marks'], tuple(map(tuple, spec['marked_edges'])),
                               spec['kind'] == 'mixed', include_lows=mode == 'full-incidence')


def write_cnf(instance, path):
    from pysat.formula import CNF
    formula = CNF(from_clauses=list(instance.cnf_clauses()), by_ref=True)
    formula.to_file(str(path))
    return {'variables': formula.nv, 'clauses': len(formula.clauses)}


def initialize_package(output, source_root, marks, cadical):
    output.mkdir(parents=True, exist_ok=True)
    manifest_path = output / 'manifest.json'
    if manifest_path.exists():
        manifest = json.loads(manifest_path.read_text())
        require(manifest['marks'] == marks, 'Resume marked-count selection changed')
        inspect_package(output, manifest, complete=False)
        require(manifest['provenance']['solver'] == binary_identity(cadical), 'Resume solver identity changed')
        require(runtime_versions(manifest['provenance']['python']) == runtime_versions(runtime_python()), 'Resume Python/dependencies changed')
        return manifest
    require(not any(output.iterdir()), 'New package directory must be empty')
    source_dir = output / 'sources'
    source_dir.mkdir()
    sources = []
    for name in source_closure(source_root):
        target = source_dir / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source_root / name, target)
        sources.append(file_info(output, target))
    for name, digest in GENERATOR_HASHES.items():
        require(sha256(source_dir / name) == digest, f'Unpinned original generator: {name}')
    revision = subprocess.run(['git', 'rev-parse', 'HEAD'], cwd=source_root, capture_output=True, text=True, check=True).stdout.strip()
    manifest = {
        'schema': SCHEMA, 'base_research_commit': BASE_COMMIT, 'marks': marks,
        'assumptions': ASSUMPTIONS, 'obligations': OBLIGATIONS, 'created_utc': utc_now(),
        'expected_profiles': len(expected_profiles(marks)), 'status': 'incomplete', 'profiles': [],
        'provenance': {'repository': 'https://github.com/Drefetr/open-math-agents',
                       'tool_checkout_commit': revision, 'source_files': sources,
                       'python': runtime_python(), 'solver': binary_identity(cadical),
                       'generation_command': [sys.executable, *sys.argv],
                       'cardinality_encoder': 'pysat.card.CardEnc.atmost with pinned default encoding'},
    }
    atomic_json(manifest_path, manifest)
    return manifest


def generate_one(output, spec, generator, solver, timeout):
    from pysat.solvers import Solver
    mode = 'full-incidence'
    selection = {'rule': 'full formula for q=10,11; otherwise use high-only if GlueCard4 proves it UNSAT'}
    if spec['marks'] >= 12:
        high = build_instance(generator, spec, 'high-only')
        with Solver(name='gluecard4') as probe:
            high.append_native(probe)
            selection['high_only_native_unsat'] = not probe.solve()
        if selection['high_only_native_unsat']:
            mode, instance = 'high-only', high
        else:
            instance = build_instance(generator, spec, mode)
    else:
        instance = build_instance(generator, spec, mode)
    directory = output / 'artifacts' / f'r{spec["marks"]}'
    directory.mkdir(parents=True, exist_ok=True)
    formula = directory / (spec['stem'] + '.cnf')
    proof = directory / (spec['stem'] + '.lrat')
    log = directory / (spec['stem'] + '.solver.log')
    sizes = write_cnf(instance, formula)
    if proof.exists():
        proof.unlink()  # An interrupted profile must not reuse a stale proof.
    result = run_logged([solver, '-q', '--lrat', str(formula), str(proof)], log, timeout)
    require(result['exit_code'] == 20, f'{spec["id"]}: solver did not return UNSAT (exit {result["exit_code"]})')
    require(proof.is_file() and proof.stat().st_size > 0, f'{spec["id"]}: missing or empty LRAT proof')
    record = {**spec, 'formula_mode': mode, 'selection': selection,
              'formula': {**compress_artifact(output, formula), **sizes}, 'proof': compress_artifact(output, proof),
              'solver': {**result, 'status': 'UNSAT', 'log': file_info(output, log)}}
    atomic_json(output / 'receipts' / (spec['id'] + '.json'), record)
    return record


def validate_record(output, record, spec, require_check=False):
    for key, expected in spec.items():
        require(record.get(key) == expected, f'{spec["id"]}: semantic profile mismatch at {key}')
    mode = record.get('formula_mode')
    require(mode in ('full-incidence', 'high-only'), f'{spec["id"]}: unknown formula mode')
    require(mode != 'high-only' or spec['marks'] >= 12, f'{spec["id"]}: high-only not allowed here')
    prefix = f'artifacts/r{spec["marks"]}/{spec["stem"]}'
    for key, suffix in (('formula', '.cnf.gz'), ('proof', '.lrat.gz')):
        require(record.get(key, {}).get('path') == prefix + suffix, f'{spec["id"]}: wrong {key} path')
        validate_file(output, record[key])
        require(record[key].get('compression') == 'gzip' and len(record[key].get('uncompressed_sha256', '')) == 64,
                f'{spec["id"]}: missing uncompressed identity')
    require(record['proof']['uncompressed_bytes'] > 0, f'{spec["id"]}: empty proof')
    require(record.get('solver', {}).get('exit_code') == 20 and record['solver'].get('status') == 'UNSAT', f'{spec["id"]}: no successful UNSAT run')
    validate_file(output, record['solver']['log'])
    if require_check:
        checked = record.get('checker', {})
        require(checked.get('exit_code') == 0 and checked.get('status') == 'accepted', f'{spec["id"]}: no successful replay')
        log = validate_file(output, checked['log'])
        require(log.read_text().strip() == 'Lean LRAT checker accepted 1 certificate', f'{spec["id"]}: invalid checker acknowledgement')
        require(checked.get('regenerated_cnf_sha256') == record['formula']['uncompressed_sha256'], f'{spec["id"]}: CNF was not reproduced')


def inspect_package(output, manifest=None, *, complete=True, require_check=False):
    manifest = manifest or json.loads((output / 'manifest.json').read_text())
    require(manifest.get('schema') == SCHEMA, 'Unknown manifest schema')
    require(manifest.get('base_research_commit') == BASE_COMMIT, 'Wrong research baseline')
    require(manifest.get('assumptions') == ASSUMPTIONS, 'Changed mathematical scope')
    require(manifest.get('obligations') == OBLIGATIONS, 'Changed or omitted proof obligations')
    expected = {item['id']: item for item in expected_profiles(manifest['marks'])}
    require(manifest.get('expected_profiles') == len(expected), 'Incorrect expected profile count')
    source_paths = set()
    for info in manifest['provenance']['source_files']:
        require(info['path'] not in source_paths, 'Duplicate source dependency')
        source_paths.add(info['path'])
        validate_file(output, info)
    require(source_paths == {'sources/' + name for name in source_closure(output / 'sources')}, 'Incomplete transitive source closure')
    for name, digest in GENERATOR_HASHES.items():
        require(sha256(output / 'sources' / name) == digest, f'Unpinned original source: {name}')
    seen, artifact_paths = set(), set()
    for record in manifest['profiles']:
        identity = record.get('id')
        require(identity in expected, f'Unexpected profile: {identity}')
        require(identity not in seen, f'Duplicate profile: {identity}')
        seen.add(identity)
        validate_record(output, record, expected[identity], require_check)
        for key in ('formula', 'proof'):
            path = record[key]['path']
            require(path not in artifact_paths, f'Reused artifact: {path}')
            artifact_paths.add(path)
    if complete:
        missing = sorted(expected.keys() - seen)
        require(not missing, f'Missing {len(missing)} profiles: {missing[:5]}')
        actual = {p.relative_to(output).as_posix() for suffix in ('*.cnf', '*.lrat', '*.cnf.gz', '*.lrat.gz') for p in (output / 'artifacts').rglob(suffix)}
        require(actual == artifact_paths, 'Unexpected or missing CNF/LRAT files in package')
    if require_check:
        verification = manifest.get('verification', {})
        require(verification.get('checker_artifacts'), 'Missing checker build artifacts')
        for info in verification['checker_artifacts']:
            validate_file(output, info)
        binary_digest = verification['checker_build']['binary']['sha256']
        require(all(record['checker']['binary_sha256'] == binary_digest for record in manifest['profiles']),
                'Replay checker binary mismatch')
    return manifest


def generate(args):
    output = args.output.resolve()
    marks = sorted(args.marks)
    expected_profiles(marks)
    manifest = initialize_package(output, Path(__file__).resolve().parent, marks, args.cadical)
    specs = {spec['id']: spec for spec in expected_profiles(marks)}
    records = {record['id']: record for record in manifest['profiles']}
    for receipt in (output / 'receipts').rglob('*.json') if (output / 'receipts').exists() else []:
        record = json.loads(receipt.read_text())
        require(record.get('id') in specs, f'Unexpected resume receipt: {receipt}')
        validate_record(output, record, specs[record['id']])
        if record['id'] not in records:
            records[record['id']] = record
    generator = load_generator(output / 'sources')
    solver = manifest['provenance']['solver']['path']
    pending = [spec for identity, spec in specs.items() if identity not in records]
    with ThreadPoolExecutor(max_workers=args.jobs) as executor:
        futures = {executor.submit(generate_one, output, spec, generator, solver, args.timeout): spec for spec in pending}
        try:
            for future in as_completed(futures):
                record = future.result()
                records[record['id']] = record
                manifest['profiles'] = [records[key] for key in specs if key in records]
                manifest['status'] = 'incomplete'
                atomic_json(output / 'manifest.json', manifest)
                print(f'{len(records)}/{len(specs)} {record["id"]}: {record["formula_mode"]} UNSAT; proof recorded', flush=True)
        except BaseException:
            for future in futures:
                future.cancel()
            raise
    manifest['profiles'] = [records[key] for key in specs]
    inspect_package(output, manifest)
    manifest['status'] = 'generated-awaiting-replay'
    atomic_json(output / 'manifest.json', manifest)
    print(f'Generated complete family of {len(records)} certificates; run verify to replay them.')


def build_checker(args):
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    source = Path(__file__).resolve().parent / CHECKER
    lean = binary_identity(args.lean)
    require_pinned_lean(lean)
    leanc_name = 'leanc.exe' if os.name == 'nt' else 'leanc'
    checker_name = 'checker.exe' if os.name == 'nt' else 'checker'
    leanc_path = str(Path(args.leanc or Path(lean['path']).with_name(leanc_name)).resolve())
    c_file, executable = output / 'checker.c', output / checker_name
    for stale in (c_file, executable):
        if stale.exists():
            stale.unlink()
    steps = []
    for command, name in [([lean['path'], '-c', str(c_file), str(source)], 'lean-build.log'),
                          ([leanc_path, '-O2', str(c_file), '-o', str(executable)], 'leanc-build.log')]:
        result = run_logged(command, output / name)
        require(result['exit_code'] == 0, f'Checker build failed; see {output / name}')
        steps.append({**result, 'log': file_info(output, output / name)})
    require(executable.is_file(), 'Compiler did not produce a fresh checker executable')
    metadata = {'lean': lean, 'leanc': {'path': leanc_path, 'sha256': sha256(leanc_path)},
                'checker_source_sha256': sha256(source), 'binary': file_info(output, executable),
                'steps': steps, 'created_utc': utc_now()}
    atomic_json(output / 'build.json', metadata)
    print(f'Built checker: {executable}')


def verify_one(output, record, generator, executable, binary_digest, timeout):
    instance = build_instance(generator, record, record['formula_mode'])
    with tempfile.TemporaryDirectory(prefix='erdos151-cnf-') as folder:
        regenerated = Path(folder) / 'formula.cnf'
        sizes = write_cnf(instance, regenerated)
        digest = sha256(regenerated)
        require(digest == record['formula']['uncompressed_sha256'], f'{record["id"]}: regenerated CNF differs')
        require(all(record['formula'][key] == value for key, value in sizes.items()), f'{record["id"]}: CNF dimensions differ')
        formula = materialize_artifact(output, record['formula'], Path(folder) / 'recorded.cnf')
        proof = materialize_artifact(output, record['proof'], Path(folder) / 'proof.lrat')
        log = output / 'replay' / (record['id'] + '.log')
        checked = run_logged([str(executable), '--pair', str(formula), str(proof)], log, timeout)
    require(checked['exit_code'] == 0, f'{record["id"]}: Lean LRAT replay failed; see {log}')
    require(log.read_text().strip() == 'Lean LRAT checker accepted 1 certificate', f'{record["id"]}: unexpected checker output')
    return {**record, 'checker': {**checked, 'status': 'accepted', 'log': file_info(output, log),
                                 'regenerated_cnf_sha256': digest, 'binary_sha256': binary_digest}}


def verify(args):
    output = args.output.resolve()
    manifest = inspect_package(output)
    current_python = runtime_python()
    require(runtime_versions(manifest['provenance']['python']) == runtime_versions(current_python), 'Regeneration Python/dependency versions differ from recorded runtime')
    build_dir = args.checker_build.resolve()
    validate_trusted_checker_source(output)
    # A manifest or pre-existing build.json is not a trust anchor. Rebuild from
    # this runner's adjacent source using the explicitly supplied trusted Lean
    # toolchain before inspecting the resulting binary/build records.
    build_checker(argparse.Namespace(output=build_dir, lean=args.lean, leanc=args.leanc))
    build = json.loads((build_dir / 'build.json').read_text())
    executable = validate_file(build_dir, build['binary'])
    require(build['checker_source_sha256'] == sha256(output / 'sources' / CHECKER), 'Checker source differs from package')
    require_pinned_lean(build['lean'])
    for step in build['steps']:
        require(step['exit_code'] == 0, 'Checker build was unsuccessful')
        validate_file(build_dir, step['log'])
    checker_artifacts = []
    for info in [build['binary'], *(step['log'] for step in build['steps'])]:
        target = output / 'runtime' / 'checker' / info['path']
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(build_dir / info['path'], target)
        checker_artifacts.append(file_info(output, target))
    verifier_source = output / 'runtime' / 'verifier' / Path(__file__).name
    verifier_source.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(Path(__file__).resolve(), verifier_source)
    checker_artifacts.append(file_info(output, verifier_source))
    generator = load_generator(output / 'sources')
    manifest['status'] = 'replay-in-progress'
    manifest['verification'] = {'started_utc': utc_now(), 'checker_build': build,
                                 'checker_artifacts': checker_artifacts, 'python': current_python,
                                 'verifier_source_sha256': sha256(verifier_source),
                                 'command': [sys.executable, *sys.argv],
                                 'scope': 'Regenerated CNF identity and executable Lean LRAT replay; not an end-to-end graph theorem'}
    atomic_json(output / 'manifest.json', manifest)
    checked_count = 0
    with ThreadPoolExecutor(max_workers=args.jobs) as executor:
        futures = {executor.submit(verify_one, output, record, generator, executable,
                                   build['binary']['sha256'], args.timeout): index
                   for index, record in enumerate(manifest['profiles'])}
        try:
            for future in as_completed(futures):
                record = future.result()
                manifest['profiles'][futures[future]] = record
                checked_count += 1
                atomic_json(output / 'manifest.json', manifest)
                print(f'{checked_count}/{len(manifest["profiles"])} {record["id"]}: regenerated + Lean LRAT accepted', flush=True)
        except BaseException:
            for future in futures:
                future.cancel()
            raise
    inspect_package(output, manifest, require_check=True)
    manifest['status'] = 'verified-formulas-not-graph-theorem'
    manifest['verification']['completed_utc'] = utc_now()
    atomic_json(output / 'manifest.json', manifest)
    print(f'Full replay accepted {len(manifest["profiles"])} certificates. Written proof obligations remain explicit.')


def archive(args):
    output = args.output.resolve()
    manifest = inspect_package(output, require_check=True)
    require(manifest['status'] == 'verified-formulas-not-graph-theorem', 'Only a fully replayed package can be archived')
    target = args.archive.resolve()
    require(not target.is_relative_to(output), 'Archive must be outside package')
    target.parent.mkdir(parents=True, exist_ok=True)
    with target.open('wb') as raw, gzip.GzipFile(filename='', mode='wb', fileobj=raw, mtime=0, compresslevel=6) as compressed:
        with tarfile.open(fileobj=compressed, mode='w|') as tar:
            for path in sorted(output.rglob('*')):
                require(not path.is_symlink(), f'Symlink cannot be archived: {path}')
                if path.is_file():
                    info = tar.gettarinfo(str(path), arcname='seven-spoke-certificates/' + path.relative_to(output).as_posix())
                    info.uid = info.gid = info.mtime = 0
                    info.uname = info.gname = ''
                    info.mode = 0o644
                    with path.open('rb') as stream:
                        tar.addfile(info, stream)
    checksum = sha256(target)
    target.with_suffix(target.suffix + '.sha256').write_text(f'{checksum}  {target.name}\n')
    print(f'{checksum}  {target} ({target.stat().st_size} bytes)')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    generate_parser = commands.add_parser('generate', help='Generate/resume the exact certificate families')
    generate_parser.add_argument('--output', type=Path, required=True)
    generate_parser.add_argument('--marks', type=int, nargs='+', default=list(COUNTS))
    generate_parser.add_argument('--cadical', required=True)
    generate_parser.add_argument('--jobs', type=int, choices=range(1, 5), default=2)
    generate_parser.add_argument('--timeout', type=float, default=None)
    generate_parser.set_defaults(action=generate)
    build_parser = commands.add_parser('build-checker', help='Compile the recorded Lean checker')
    build_parser.add_argument('--lean', required=True)
    build_parser.add_argument('--leanc')
    build_parser.add_argument('--output', type=Path, required=True)
    build_parser.set_defaults(action=build_checker)
    verify_parser = commands.add_parser('verify', help='Regenerate every CNF and replay every LRAT proof')
    verify_parser.add_argument('--output', type=Path, required=True)
    verify_parser.add_argument('--checker-build', type=Path, required=True)
    verify_parser.add_argument('--lean', required=True, help='Trusted official Lean 4.33.1 executable; checker is freshly rebuilt')
    verify_parser.add_argument('--leanc', help='Trusted leanc executable; defaults to the sibling of --lean')
    verify_parser.add_argument('--timeout', type=float, default=None)
    verify_parser.add_argument('--jobs', type=int, choices=range(1, 5), default=2)
    verify_parser.set_defaults(action=verify)
    inspect_parser = commands.add_parser('inspect', help='Integrity and coverage only; does not replay proofs')
    inspect_parser.add_argument('--output', type=Path, required=True)
    inspect_parser.set_defaults(action=lambda args: print(f'Integrity/coverage valid for {len(inspect_package(args.output.resolve())["profiles"])} profiles; this command did not replay proofs.'))
    archive_parser = commands.add_parser('archive', help='Archive a fully verified certificate family')
    archive_parser.add_argument('--output', type=Path, required=True)
    archive_parser.add_argument('--archive', type=Path, required=True)
    archive_parser.set_defaults(action=archive)
    args = parser.parse_args()
    try:
        args.action(args)
    except (VerificationError, subprocess.TimeoutExpired, OSError, KeyError, TypeError, json.JSONDecodeError) as error:
        parser.exit(1, f'Certificate verification failed: {error}\n')


if __name__ == '__main__':
    main()
