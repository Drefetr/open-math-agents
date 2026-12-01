"""Replay the finite checks for the four-spoke grade-eleven proof."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


SOURCE = Path(__file__).resolve().parent
REPO = SOURCE.parent
RUST = ('rustc', '+1.98.1')
MODES = ('0-1-1', '0-1-2', '1-0-2')
GEN_FIELDS = ('profiles', 'cuts', 'viableCuts', 'completions')
TWELVE_FIELDS = ('graphs', 'optimistic', 'labels', 'typed', 'incidence', 'cover')
ELEVEN_FIELDS = ('profiles', 'cuts', 'graphs', 'cheap', 'optimistic', 'labels', 'typed', 'incidence', 'cover')
TWELVE_INPUTS = {
    '0-1-1': ('2ddddce2a3553716cf476fa97e3e6b8f1b06aa5d4d31897045e55e98acba32d1',
              (824, 820005, 108554, 71253), (71253, 0, 0, 0, 0, 0)),
    '0-1-2': ('26fab6f8ad6959fca0ad6e90907df7e8d229de9c7184f671b30107fa14d8dfc2',
              (9110, 6245093, 2289051, 1327105), (1327105, 340, 349, 349, 341, 151)),
    '1-0-2': ('bf825b2535bf7991ae44a2590620e291eb4842206cb4c20a453397cafb2ef2f3',
              (999, 79103, 20138, 59631), (59631, 0, 0, 0, 0, 0)),
}
ELEVEN_EXPECTED = {
    'old-t': (72, 25562, 25562, 147, 0, 0, 0, 0, 0),
    'no-old-t': (453, 23553, 2992951, 464980, 14, 14, 14, 14, 14),
}


def require_equal(label, actual, expected):
    if actual != expected:
        raise AssertionError(f'{label}: expected {expected!r}, got {actual!r}')


def check_hash(path, expected):
    with path.open('rb') as data:
        require_equal(path.name + ' SHA-256', hashlib.file_digest(data, 'sha256').hexdigest(), expected)


def report(label, data):
    print(f'{label} {json.dumps(data, separators=(",", ":"))}', flush=True)


class Replay:
    def __init__(self, build):
        self.build = build
        self.env = os.environ.copy()
        self.env.pop('PYTHONOPTIMIZE', None)
        self.env['PYTHONDONTWRITEBYTECODE'] = '1'

    def run(self, *command):
        return subprocess.run(command, cwd=self.build, env=self.env, encoding='utf-8',
                              stdout=subprocess.PIPE, check=True).stdout

    def python(self, script, *args):
        return json.loads(self.run(sys.executable, SOURCE / script, *args))

    def compile(self, name):
        module = self.build / f'{name}.wasm'
        self.run(*RUST, '-O', '--edition=2021', '--target', 'wasm32-wasip1',
                 SOURCE / f'{name}.rs', '-o', module)
        return module

    def wasm(self, module, name, *args):
        output = self.run('node', '--no-warnings', SOURCE / 'run_wasi.js', module, *args)
        path = self.build / f'{name}.jsonl'
        path.write_text(output, encoding='utf-8', newline='\n')
        *models, stats = output.splitlines()
        matched = re.fullmatch(r'Counts \{ (\w+: \d+(?:, \w+: \d+)*) \}', stats)
        if not matched:
            raise AssertionError(f'{name}: invalid census line {stats!r}')
        counts = {key: int(value) for key, value in (part.split(': ') for part in matched[1].split(', '))}
        for row in models:
            json.loads(row)
        return path, counts, len(models)

    def x(self):
        old_x = json.loads(self.run('node', REPO / 'Order67FourteenHighThirteenFourSpokeOldXCheck.js'))
        require_equal('old X', old_x, dict(graphs=464, feasibleGraphs=14, labels=22, oldX=22, probes=22,
                                          globalCoverage=0, rootCoverage=0, survivors=0, minimumIncidence=331))
        report('Old X', old_x)
        four_x = json.loads(self.run('node', REPO / 'Order67FourteenHighThirteenFourSpokeFourXCheck.js'))
        require_equal('four X', four_x, {
            'stats': {'wGraphs': 12, 'skeletons': 516, 'optimistic': 15, 'labels': 129, 'global': 0},
            'partitions': [dict(labels=129, minIncidence=304), dict(labels=0, minIncidence=None),
                           dict(labels=0, minIncidence=None)],
        })
        report('Four X', four_x)

    def old_v(self):
        for mode, graphs, labels in [('thirteen', 1, 625), ('twelve-drop', 2815, 0), ('twelve-keep', 299, 18432)]:
            print(f'Checking old V {mode}', flush=True)
            expected = json.loads((SOURCE / 'old_v_twelve_keep.json').read_text(encoding='utf-8')) if mode == 'twelve-keep' else []
            data = self.python('old_v.py', mode)
            require_equal(mode, data, {'projections': graphs, 'labels': labels, 'survivors': expected})
            report(f'Old V {mode}', dict(projections=graphs, labels=labels, survivors=len(expected)))

        input_path = self.build / 'old-v-eleven.bin'
        require_equal('old V eleven export', self.python('old_v.py', 'eleven', '--export', input_path),
                      {'projections': 441088})
        check_hash(input_path, '6e545444cb22a921c9d014bddf009b0df2124dfb440d58d56fb52718bb4b9087')
        _, counts, models = self.wasm(self.compile('old_v_eleven'), 'old-v-eleven', '--input', input_path)
        require_equal('old V eleven', counts, dict(graphs=441088, optimistic=0, labels=0, typed=0, incidence=0))
        require_equal('old V eleven models', models, 0)
        report('Old V eleven', counts)

        conditional = self.python('old_v.py', 'root-thirteen')
        require_equal('root thirteen', conditional, dict(projections=1861, labels=0, survivors=[]))
        report('Root thirteen', dict(projections=1861, labels=0, survivors=0))

    def twelve(self):
        print('Generating the three root-twelve swap scopes', flush=True)
        generated = self.run('node', SOURCE / 'twelve_gen.js', '--output-dir', self.build, *MODES)
        require_equal('root twelve generator', [json.loads(line) for line in generated.splitlines()], [
            {'mode': mode, 'stats': dict(zip(GEN_FIELDS, TWELVE_INPUTS[mode][1]))} for mode in MODES])
        module = self.compile('twelve')
        for mode in MODES:
            pin, cuts, expected = TWELVE_INPUTS[mode]
            binary = self.build / f'twelve-{mode}.bin'
            check_hash(binary, pin)
            path, counts, models = self.wasm(module, f'twelve-{mode}', '--input', binary)
            require_equal(mode, counts, dict(zip(TWELVE_FIELDS, expected)))
            require_equal(f'{mode} models', models, counts['cover'])
            report(f'Root twelve {mode}', {**dict(zip(GEN_FIELDS, cuts)), **counts})
            if models:
                refined = self.build / 'twelve-refined.json'
                low = self.python('twelve_low.py', path, refined)
                require_equal('root twelve refinement', low,
                              {'inputs': 151, 'survivors': 114, 'outcomes': {'cover': 15, 'pass': 114, 'terminal': 22}})
                report('Root twelve refinement', low)
                check_hash(refined, '1ecf6dc1d49daa6cf596b946536400cd5c825ed037ad4b3b8524df11a78abbb7')
                self.certificates('twelve', refined, 114,
                                  'b82ea0e1972173c514c09e7add818511fd4334f6b58bd4d72a598230a93c491a')

    def eleven(self):
        module = self.compile('eleven')
        for mode, expected in ELEVEN_EXPECTED.items():
            print(f'Checking root eleven {mode}', flush=True)
            path, counts, models = self.wasm(module, f'eleven-{mode}', mode)
            require_equal(mode, counts, dict(zip(ELEVEN_FIELDS, expected)))
            require_equal(f'{mode} models', models, counts['cover'])
            report(f'Root eleven {mode}', counts)
            if models:
                refined = self.build / 'eleven-refined.json'
                low = self.python('eleven_low.py', path, refined)
                require_equal('root eleven refinement', low,
                              {'inputs': 14, 'survivors': 5, 'outcomes': {'pass': 5, 'terminal': 9}})
                report('Root eleven refinement', low)
                check_hash(refined, '25019f4330000048589a6038896a6560a584618f994e328a08f45f86c01f411b')
                self.certificates('eleven', refined, 5,
                                  'c59ee8bd792de035096bae1c66da24e50ea327caf9a19d49fef355ecee81b604',
                                  [-3, -3, -4, -1, -1])

    def certificates(self, family, refined, count, sha, bounds=None):
        saved = SOURCE / f'{family}_certificates.json'
        check_hash(saved, sha)
        result = self.python(f'{family}_patterns.py', refined, saved)
        require_equal(f'{family} certificate count', (result['verified'], len(result['rhs'])), (count, count))
        require_equal(f'{family} bound sign', all(type(b) is int and b < 0 for b in result['rhs']), True)
        if bounds is not None:
            require_equal(f'{family} exact bounds', result['rhs'], bounds)
        report(f'Root {family} certificates', dict(verified=count, bounds=[min(result['rhs']), max(result['rhs'])]))

    def run_phases(self, phases):
        report('Tools', dict(python=sys.version.split()[0], node=self.run('node', '--version').strip()))
        if any(phase != 'x' for phase in phases):
            rust = self.run(*RUST, '--version').strip()
            require_equal('pinned Rust version', rust.split()[1], '1.98.1')
            print(rust, flush=True)
        for phase in phases:
            getattr(self, phase.replace('-', '_'))()
        print('All requested finite replay assertions passed.', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    phases = ('x', 'old-v', 'twelve', 'eleven')
    parser.add_argument('phase', nargs='?', default='all', choices=('all', *phases))
    parser.add_argument('--build-dir', type=Path,
                        help='retain generated files in a fresh subdirectory, outside the checkout or under .local')
    args = parser.parse_args()
    selected = phases if args.phase == 'all' else (args.phase,)
    if args.build_dir is None:
        with tempfile.TemporaryDirectory(prefix='order67-four-spoke-') as build:
            Replay(Path(build)).run_phases(selected)
        return

    parent = args.build_dir.resolve()
    if parent.is_relative_to(REPO) and not parent.is_relative_to(REPO / '.local'):
        parser.error('--build-dir must be outside the checkout or under its ignored .local directory')
    parent.mkdir(parents=True, exist_ok=True)
    build = Path(tempfile.mkdtemp(prefix='order67-four-spoke-', dir=parent))
    print(f'Generated files: {build}', flush=True)
    Replay(build).run_phases(selected)


if __name__ == '__main__':
    main()
