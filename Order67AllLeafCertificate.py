"""Generate and independently check the unrestricted fourteen-mark certificate.

This driver records incomplete attempts as incomplete. Only successful checks
by both the Lean LRAT runner and lrat-trim set certificate_checked to true.
"""

import argparse
import ast
from datetime import datetime, timezone
from importlib.metadata import version
import json
from pathlib import Path
import platform
import shutil
import subprocess
from time import monotonic

from Order67AllLeafCNF import EXPECTED_CNF, export_cnf, file_hash, record_formula, self_test
from Order67AllLeafSparseCNF import (
    EXPECTED_CNF as SPARSE_CNF, export_cnf as export_sparse, self_test as sparse_self_test,
)


BASE_REVISION = 'e571622c506979b9f7a4736a5a1ded5c94a5e06a'


def timestamp():
    return datetime.now(timezone.utc).isoformat()


def write_report(path, report):
    temporary = path.with_suffix('.partial')
    temporary.write_text(json.dumps(report, indent=2) + '\n')
    temporary.replace(path)


def source_hashes():
    root = Path(__file__).resolve().parent
    pending = [Path(__file__).resolve()]
    found = {}
    while pending:
        path = pending.pop()
        if path.name in found:
            continue
        found[path.name] = file_hash(path)
        for node in ast.walk(ast.parse(path.read_text())):
            if isinstance(node, ast.ImportFrom) and node.module:
                candidate = root / (node.module.replace('.', '/') + '.py')
                if candidate.is_file():
                    pending.append(candidate)
            elif isinstance(node, ast.Import):
                for name in node.names:
                    candidate = root / (name.name.replace('.', '/') + '.py')
                    if candidate.is_file():
                        pending.append(candidate)
    return dict(sorted(found.items()))


def executable_info(path, version_args=None):
    path = Path(path).resolve()
    result = {'path': str(path), 'sha256': file_hash(path)}
    if version_args:
        result['version'] = subprocess.check_output([str(path), *version_args], text=True).strip()
    return result


def resolve_executable(path):
    if path.is_file():
        return path.resolve()
    found = shutil.which(str(path))
    if found is None:
        raise FileNotFoundError(f'Executable not found: {path}')
    return Path(found).resolve()


def run_logged(command, log_path):
    start = monotonic()
    with log_path.open('w') as stream:
        process = subprocess.run(command, stdout=stream, stderr=subprocess.STDOUT, check=False)
    return {
        'command': [str(part) for part in command],
        'returncode': process.returncode,
        'wall_seconds': monotonic() - start,
        'log': log_path.name,
        'log_sha256': file_hash(log_path),
    }


def verify(directory, report, *, lean_checker, lrat_checker):
    formula = directory / 'unrestricted.cnf'
    proof = directory / 'unrestricted.lrat'
    normalized = directory / 'unrestricted.trimmed.lrat'
    if file_hash(formula) != report['export']['cnf']['sha256']:
        raise ValueError('CNF hash does not match the export record')
    if not proof.is_file() or not proof.stat().st_size:
        raise ValueError('Missing LRAT proof')
    report['proof'] = {'path': proof.name, 'bytes': proof.stat().st_size, 'sha256': file_hash(proof)}
    report['status'] = 'checking'
    write_report(directory / 'certificate.json', report)

    trim = run_logged([str(lrat_checker), str(formula), str(proof), str(normalized)],
                      directory / 'lrat-trim.log')
    trim['executable'] = executable_info(lrat_checker, ['--version'])
    trim['accepted_refutation'] = trim['returncode'] == 20 and 's VERIFIED' in (
        directory / trim['log']).read_text()
    report['lrat_trim'] = trim
    write_report(directory / 'certificate.json', report)
    if not trim['accepted_refutation']:
        raise ValueError('lrat-trim did not verify a complete refutation')
    report['normalized_proof'] = {
        'path': normalized.name, 'bytes': normalized.stat().st_size, 'sha256': file_hash(normalized),
    }

    lean = run_logged([str(lean_checker), '--pair', str(formula), str(normalized)], directory / 'lean.log')
    lean['executable'] = executable_info(lean_checker)
    lean['accepted_refutation'] = lean['returncode'] == 0 and (
        'Lean LRAT checker accepted 1 certificate' in (directory / lean['log']).read_text())
    report['lean'] = lean
    if not lean['accepted_refutation']:
        write_report(directory / 'certificate.json', report)
        raise ValueError('Lean did not verify the formula/proof pair')
    report['status'] = 'checked'
    report['certificate_checked'] = True
    report['completed_utc'] = timestamp()
    write_report(directory / 'certificate.json', report)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--cadical', type=Path)
    parser.add_argument('--lean-checker', type=Path)
    parser.add_argument('--lrat-checker', type=Path)
    parser.add_argument('--time-limit', type=int, default=0,
                        help='CaDiCaL wall seconds; zero means no time limit.')
    parser.add_argument('--export-only', action='store_true')
    parser.add_argument('--check-only', action='store_true')
    parser.add_argument('--reuse-cnf', action='store_true',
                        help='Reuse a hash-verified export in this directory.')
    parser.add_argument('--encoding', choices=('binary', 'sparse'), default='binary',
                        help='Choose the exact base CNF or its entailed sparse-bound augmentation.')
    parser.add_argument('--base-cnf', type=Path,
                        help='Pinned binary CNF used when generating the sparse augmentation.')
    args = parser.parse_args()
    if args.time_limit < 0:
        parser.error('--time-limit cannot be negative')
    if args.export_only and args.check_only:
        parser.error('--export-only and --check-only are mutually exclusive')
    if not args.export_only and (args.lean_checker is None or args.lrat_checker is None):
        parser.error('Certificate checking requires --lean-checker and --lrat-checker')
    if not args.export_only and not args.check_only and args.cadical is None:
        parser.error('Certificate generation requires --cadical')
    if args.encoding == 'sparse' and not (args.check_only or args.reuse_cnf) and args.base_cnf is None:
        parser.error('Generating the sparse encoding requires --base-cnf')
    for name in ('cadical', 'lean_checker', 'lrat_checker'):
        if getattr(args, name) is not None:
            setattr(args, name, resolve_executable(getattr(args, name)))

    directory = args.directory.resolve()
    directory.mkdir(parents=True, exist_ok=True)
    formula = directory / 'unrestricted.cnf'
    proof = directory / 'unrestricted.lrat'
    export_record = directory / 'unrestricted.export.json'
    report_path = directory / 'certificate.json'
    report = {
        'schema': 1,
        'base_revision': BASE_REVISION,
        'started_utc': timestamp(),
        'source_sha256': source_hashes(),
        'runtime': {'python': platform.python_version(), 'python_sat': version('python-sat')},
        'certificate_checked': False,
        'status': 'preparing',
        'encoding_self_test_assignments': self_test(),
    }
    if args.check_only or args.reuse_cnf:
        exported = json.loads(export_record.read_text())
        _, native = record_formula()
        if native != exported['native_formula']:
            raise ValueError('Export record differs from the current unrestricted native formula')
        identities = {
            'shared-equivalent-binary-adder-v1': EXPECTED_CNF,
            'shared-binary-plus-sparse-residual-totalizers-v1': SPARSE_CNF,
        }
        expected = identities.get(exported['encoding'])
        if expected is None or any(exported['cnf'][key] != value for key, value in expected.items()):
            raise ValueError('Export record does not describe the pinned ordinary CNF')
        if file_hash(formula) != exported['cnf']['sha256']:
            raise ValueError('Existing CNF differs from its export record')
        report['export'] = exported
    else:
        if formula.exists() or proof.exists():
            raise ValueError('Choose a fresh directory, --reuse-cnf, or --check-only')
        report['export'] = (export_sparse(args.base_cnf, formula) if args.encoding == 'sparse'
                            else export_cnf(formula))
        write_report(export_record, report['export'])
    if report['export']['encoding'] == 'shared-binary-plus-sparse-residual-totalizers-v1':
        report['sparse_totalizer_self_test_assignments'] = sparse_self_test()
    report['status'] = 'exported'
    write_report(report_path, report)
    if args.export_only:
        print('Exported unrestricted formula; no certificate has been checked.', flush=True)
        return

    if not args.check_only:
        if proof.exists():
            raise ValueError('Refusing to overwrite an existing proof; use a fresh directory')
        command = [str(args.cadical.resolve()), '--lrat', '--no-witness']
        if args.time_limit:
            command += ['-t', str(args.time_limit)]
        command += [str(formula), str(proof)]
        report['status'] = 'solving'
        report['solver'] = {'executable': executable_info(args.cadical, ['--version']), 'command': command}
        write_report(report_path, report)
        solver = run_logged(command, directory / 'cadical.log')
        solver['executable'] = report['solver']['executable']
        report['solver'] = solver
        if solver['returncode'] != 20:
            report['status'] = 'incomplete'
            report['completed_utc'] = timestamp()
            write_report(report_path, report)
            raise SystemExit('No UNSAT result; retained the log and partial proof, certificate_checked=false.')
        report['status'] = 'unsat-unchecked'
        write_report(report_path, report)
    else:
        # Preserve provenance of an earlier independently launched solver run.
        earlier = directory / 'solver-run.json'
        if earlier.exists():
            report['solver'] = json.loads(earlier.read_text())
        report['status'] = 'proof-supplied-unchecked'
        write_report(report_path, report)
    try:
        verify(directory, report, lean_checker=args.lean_checker.resolve(),
               lrat_checker=args.lrat_checker.resolve())
    except Exception as error:
        report['status'] = 'check-failed'
        report['error'] = str(error)
        write_report(report_path, report)
        raise
    print('Both Lean and lrat-trim verified the unrestricted formula.', flush=True)


if __name__ == '__main__':
    main()
