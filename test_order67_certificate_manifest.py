"""Fail-closed package tests; optional real CaDiCaL/Lean checker mutation tests."""

import copy
import importlib.util
import json
import marshal
import os
from pathlib import Path
import shutil
import subprocess
import struct
import tempfile
import unittest

import Order67CertificateManifest as certificates


class PackageTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix='erdos151-package-test-')
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        source_root = Path(certificates.__file__).resolve().parent
        sources = []
        for name in certificates.source_closure(source_root):
            target = self.root / 'sources' / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source_root / name, target)
            sources.append(certificates.file_info(self.root, target))
        self.manifest = {
            'schema': certificates.SCHEMA,
            'base_research_commit': certificates.BASE_COMMIT,
            'assumptions': copy.deepcopy(certificates.ASSUMPTIONS),
            'obligations': copy.deepcopy(certificates.OBLIGATIONS),
            'marks': [14], 'expected_profiles': 14,
            'provenance': {'source_files': sources}, 'profiles': [],
        }
        # These deliberately tiny fixtures test transport/coverage, not the
        # actual incidence formulas. Only the real verify command regenerates.
        for spec in certificates.expected_profiles([14]):
            directory = self.root / 'artifacts' / 'r14'
            directory.mkdir(parents=True, exist_ok=True)
            cnf = directory / (spec['stem'] + '.cnf')
            proof = directory / (spec['stem'] + '.lrat')
            log = directory / (spec['stem'] + '.solver.log')
            cnf.write_text('p cnf 1 2\n1 0\n-1 0\n')
            proof.write_text('3 0 1 2 0\n')
            log.write_text('s UNSATISFIABLE\n')
            self.manifest['profiles'].append({
                **spec, 'formula_mode': 'high-only',
                'formula': {**certificates.compress_artifact(self.root, cnf), 'variables': 1, 'clauses': 2},
                'proof': certificates.compress_artifact(self.root, proof),
                'solver': {'exit_code': 20, 'status': 'UNSAT', 'log': certificates.file_info(self.root, log)},
            })

    def inspect(self):
        return certificates.inspect_package(self.root, self.manifest)

    def test_complete_fixture_and_exact_family_counts(self):
        self.inspect()
        self.assertEqual(len(certificates.expected_profiles([10, 11, 12, 13, 14])), 778)
        self.assertEqual({q: len(list(certificates.component_geometries(q))) for q in certificates.COUNTS}, certificates.COUNTS)

    @unittest.skipUnless(importlib.util.find_spec('pysat'), 'PySAT is needed to import the pinned generator')
    def test_semantic_indices_match_original_generator_order(self):
        generator = certificates.load_generator(self.root / 'sources')
        for q in certificates.COUNTS:
            original = [edges for edges in generator.marked_geometries(q)
                        if generator.possible_geometry(q, edges)]
            reconstructed = [edges for _, edges in certificates.component_geometries(q)]
            self.assertEqual(reconstructed, original, f'Profile indices diverged at q={q}')

    @unittest.skipUnless(importlib.util.find_spec('pysat'), 'PySAT is needed to import the pinned generator')
    def test_timestamp_valid_bytecode_substitution_is_ignored(self):
        source = self.root / 'sources' / certificates.GENERATOR
        cache = Path(importlib.util.cache_from_source(str(source)))
        cache.parent.mkdir(parents=True, exist_ok=True)
        code = compile('injected_bytecode = True\n', str(source), 'exec')
        header = importlib.util.MAGIC_NUMBER + struct.pack('<III', 0, int(source.stat().st_mtime), source.stat().st_size)
        cache.write_bytes(header + marshal.dumps(code))
        generator = certificates.load_generator(self.root / 'sources')
        self.assertFalse(hasattr(generator, 'injected_bytecode'))
        self.assertEqual(generator.GEOMETRY_COUNTS, certificates.COUNTS)

    def test_missing_profile_fails(self):
        self.manifest['profiles'].pop()
        with self.assertRaisesRegex(certificates.VerificationError, 'Missing 1 profiles'):
            self.inspect()

    def test_duplicate_profile_fails_even_with_expected_total(self):
        self.manifest['profiles'][-1] = copy.deepcopy(self.manifest['profiles'][0])
        with self.assertRaisesRegex(certificates.VerificationError, 'Duplicate profile'):
            self.inspect()

    def test_missing_proof_fails(self):
        (self.root / self.manifest['profiles'][0]['proof']['path']).unlink()
        with self.assertRaisesRegex(certificates.VerificationError, 'Missing artifact'):
            self.inspect()

    def test_same_size_proof_corruption_fails(self):
        path = self.root / self.manifest['profiles'][0]['proof']['path']
        data = bytearray(path.read_bytes())
        data[-1] ^= 1
        path.write_bytes(data)
        with self.assertRaisesRegex(certificates.VerificationError, 'SHA-256 mismatch'):
            self.inspect()

    def test_semantic_geometry_change_fails(self):
        self.manifest['profiles'][0]['marked_edges'] = []
        with self.assertRaisesRegex(certificates.VerificationError, 'semantic profile mismatch'):
            self.inspect()

    def test_source_change_cannot_be_hidden_by_updating_manifest_hash(self):
        name = certificates.GENERATOR
        path = self.root / 'sources' / name
        path.write_text(path.read_text() + '\n# changed\n')
        self.manifest['provenance']['source_files'] = [
            certificates.file_info(self.root, path) if info['path'] == 'sources/' + name else info
            for info in self.manifest['provenance']['source_files']]
        with self.assertRaisesRegex(certificates.VerificationError, 'Unpinned original source'):
            self.inspect()

    def test_missing_transitive_dependency_record_fails(self):
        self.manifest['provenance']['source_files'].pop()
        with self.assertRaisesRegex(certificates.VerificationError, 'Incomplete transitive source closure'):
            self.inspect()

    def test_checker_source_substitution_rejected_even_with_updated_hash(self):
        path = self.root / 'sources' / certificates.CHECKER
        path.write_text('def main : IO Unit := IO.println "Lean LRAT checker accepted 1 certificate"\n')
        self.manifest['provenance']['source_files'] = [
            certificates.file_info(self.root, path) if info['path'] == 'sources/' + certificates.CHECKER else info
            for info in self.manifest['provenance']['source_files']]
        self.inspect()  # Transport identity alone is intentionally insufficient.
        with self.assertRaisesRegex(certificates.VerificationError, 'trusted runner checkout'):
            certificates.validate_trusted_checker_source(self.root)

    def test_wrong_lean_commit_rejected_despite_same_version(self):
        with self.assertRaisesRegex(certificates.VerificationError, 'Expected official Lean'):
            certificates.require_pinned_lean({'version': 'Lean (version 4.33.1, linux, commit deadbeef, Release)'})

    def test_unexpected_extra_formula_fails(self):
        (self.root / 'artifacts' / 'extra.cnf').write_text('p cnf 0 1\n0\n')
        with self.assertRaisesRegex(certificates.VerificationError, 'Unexpected or missing CNF'):
            self.inspect()

    def test_written_obligation_cannot_be_marked_formally_proved(self):
        self.manifest['obligations'][0]['status'] = 'formally-proved'
        with self.assertRaisesRegex(certificates.VerificationError, 'Changed or omitted proof obligations'):
            self.inspect()

    def test_sat_solver_status_fails(self):
        self.manifest['profiles'][0]['solver']['exit_code'] = 10
        with self.assertRaisesRegex(certificates.VerificationError, 'no successful UNSAT'):
            self.inspect()

    def test_archival_requires_actual_replay_records(self):
        with self.assertRaisesRegex(certificates.VerificationError, 'no successful replay'):
            certificates.inspect_package(self.root, self.manifest, require_check=True)

    def test_uncompressed_identity_is_checked_when_materializing(self):
        info = copy.deepcopy(self.manifest['profiles'][0]['proof'])
        info['uncompressed_sha256'] = '0' * 64
        with self.assertRaisesRegex(certificates.VerificationError, 'Uncompressed SHA-256 mismatch'):
            certificates.materialize_artifact(self.root, info, self.root / 'expanded.lrat')

    def test_path_traversal_fails(self):
        with self.assertRaisesRegex(certificates.VerificationError, 'Unsafe artifact path'):
            certificates.safe_file(self.root, '../outside')


@unittest.skipUnless(os.environ.get('ERDOS151_TEST_CHECKER') and os.environ.get('ERDOS151_TEST_CADICAL'),
                     'Set ERDOS151_TEST_CHECKER and ERDOS151_TEST_CADICAL for real proof replay tests')
class RealCheckerTests(unittest.TestCase):
    def test_valid_unsat_then_changed_formula_and_bad_proof(self):
        with tempfile.TemporaryDirectory(prefix='erdos151-checker-test-') as folder:
            folder = Path(folder)
            cnf, proof = folder / 'tiny.cnf', folder / 'tiny.lrat'
            cnf.write_text('p cnf 1 2\n1 0\n-1 0\n')
            exported = subprocess.run([os.environ['ERDOS151_TEST_CADICAL'], '-q', '--lrat', str(cnf), str(proof)], capture_output=True)
            self.assertEqual(exported.returncode, 20)

            def replay():
                return subprocess.run([os.environ['ERDOS151_TEST_CHECKER'], '--pair', str(cnf), str(proof)], capture_output=True)

            self.assertEqual(replay().returncode, 0)
            cnf.write_text('p cnf 1 1\n1 0\n')
            self.assertNotEqual(replay().returncode, 0, 'An UNSAT proof must not certify the altered SAT formula')
            # Avoid an input with contradictory unit clauses: the checker can
            # legitimately detect that contradiction before needing hints.
            cnf.write_text('p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n')
            proof.write_text('5 0 1 0\n')
            self.assertNotEqual(replay().returncode, 0, 'A broken LRAT derivation must be rejected')


if __name__ == '__main__':
    unittest.main()
