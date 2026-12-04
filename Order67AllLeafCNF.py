"""Export the unrestricted fourteen-mark replay without native cardinalities.

The recorded guarded inequalities are compared, in order, with the original
native solver calls. Repeated literals are integer weights. Shared binary sums
use equivalences for every gate, and each guarded bound compares the resulting
bits. No bound on the number of terminal supports is imposed.
"""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
from time import monotonic

from pysat.solvers import Solver

from Order67FourteenHighTwelveAllLeafExact import EXPECTED_SIZE, build_formula, build_model
from Order67FourteenHighTwelveFourSupports import NativePairIncidence


EXPECTED_CARDINALITIES = 15686
EXPECTED_CLAUSE_SHA256 = '8df4acc3ae40bffb14287f96d666b4221a11f2619611c62af70b30a0ef693df1'
EXPECTED_NATIVE_SHA256 = '4776bbe018a954bc088523d72abb3bfa653817b94c8023b5117904236c94a5d8'
EXPECTED_CNF = {
    'variables': 2159762,
    'clauses': 10276667,
    'bytes': 248450197,
    'sha256': '60853064b74c669967ced832298328d1d8fd545593bcc91705afa67eed38273f',
}


def sequence_hash(value):
    return sha256(json.dumps(value, separators=(',', ':')).encode('ascii')).hexdigest()


def file_hash(path):
    digest = sha256()
    with Path(path).open('rb') as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b''):
            digest.update(chunk)
    return digest.hexdigest()


class NativeRecorder:
    def __init__(self):
        self.constraints = []

    def add_atmost(self, literals, bound):
        self.constraints.append((tuple(literals), bound))


class RecordedIncidence(NativePairIncidence):
    def __init__(self, family, solver):
        self.cardinalities = []
        super().__init__(family, solver)

    def at_most(self, literals, bound, guard=None):
        if bound < 0:
            self.cnf.append([] if guard is None else [-guard])
        elif len(literals) > bound:
            self.cardinalities.append((tuple(literals), bound, guard))

    def native_constraints(self):
        for literals, bound, guard in self.cardinalities:
            if guard is None:
                yield literals, bound
            else:
                size = len(literals)
                yield literals + (guard,) * (size - bound), size


def record_formula():
    model = build_model(None, incidence_type=RecordedIncidence)
    native = NativeRecorder()
    ordinary = build_formula(native)
    if model.cnf != ordinary or list(model.native_constraints()) != native.constraints:
        raise ValueError('Guarded recording does not reproduce the original native formula')
    if len(native.constraints) != EXPECTED_CARDINALITIES:
        raise ValueError('Unexpected native cardinality count')
    fingerprint = {
        'variables': model.variables.top,
        'ordinary_clauses': len(model.cnf),
        'native_cardinalities': len(native.constraints),
        'ordinary_clauses_sha256': sequence_hash(ordinary),
        'native_cardinalities_sha256': sequence_hash(native.constraints),
        'guarded_cardinalities_sha256': sequence_hash(model.cardinalities),
    }
    if fingerprint['ordinary_clauses_sha256'] != EXPECTED_CLAUSE_SHA256:
        raise ValueError('The original ordinary-clause stream has changed')
    if fingerprint['native_cardinalities_sha256'] != EXPECTED_NATIVE_SHA256:
        raise ValueError('The original native-cardinality stream has changed')
    return model, fingerprint


def negate(literal):
    return not literal if isinstance(literal, bool) else -literal


class BinarySums:
    """Exact Boolean gates and shared binary sums, using fresh DIMACS variables."""

    def __init__(self, top, emit):
        self.top = top
        self.emit = emit
        self.gates = {}
        self.sums = {}

    def clause(self, *literals):
        if True in (literal for literal in literals if isinstance(literal, bool)):
            return
        self.emit([literal for literal in literals if not isinstance(literal, bool)])

    def fresh(self, key):
        found = self.gates.get(key)
        if found is not None:
            return found, False
        self.top += 1
        self.gates[key] = self.top
        return self.top, True

    def conjunction(self, a, b):
        if isinstance(a, bool):
            return b if a else False
        if isinstance(b, bool):
            return a if b else False
        if a == b:
            return a
        if a == -b:
            return False
        a, b = sorted((a, b))
        out, new = self.fresh(('and', a, b))
        if new:
            self.clause(-out, a)
            self.clause(-out, b)
            self.clause(out, -a, -b)
        return out

    def exclusive_or(self, a, b):
        if isinstance(a, bool):
            return negate(b) if a else b
        if isinstance(b, bool):
            return negate(a) if b else a
        if a == b:
            return False
        if a == -b:
            return True
        a, b = sorted((a, b))
        out, new = self.fresh(('xor', a, b))
        if new:
            self.clause(-a, -b, -out)
            self.clause(a, b, -out)
            self.clause(-a, b, out)
            self.clause(a, -b, out)
        return out

    def majority(self, a, b, c):
        values = (a, b, c)
        for index, value in enumerate(values):
            other = values[:index] + values[index + 1:]
            if isinstance(value, bool):
                if value:
                    return negate(self.conjunction(negate(other[0]), negate(other[1])))
                return self.conjunction(*other)
        if a == b or a == c:
            return a
        if b == c:
            return b
        if a == -b:
            return c
        if a == -c:
            return b
        if b == -c:
            return a
        a, b, c = sorted(values)
        out, new = self.fresh(('majority', a, b, c))
        if new:
            self.clause(-a, -b, out)
            self.clause(-a, -c, out)
            self.clause(-b, -c, out)
            self.clause(a, b, -out)
            self.clause(a, c, -out)
            self.clause(b, c, -out)
        return out

    def sum_bits(self, literals):
        weights = tuple(sorted(Counter(literals).items()))
        found = self.sums.get(weights)
        if found is not None:
            return found
        maximum = len(literals)
        columns = [[] for _ in range(maximum.bit_length() + 1)]
        for literal, weight in weights:
            for bit in range(weight.bit_length()):
                if weight >> bit & 1:
                    columns[bit].append(literal)
        result = []
        for bit in range(maximum.bit_length()):
            column = columns[bit]
            while len(column) >= 3:
                a, b, c = (column.pop() for _ in range(3))
                column.append(self.exclusive_or(self.exclusive_or(a, b), c))
                columns[bit + 1].append(self.majority(a, b, c))
            if len(column) == 2:
                a, b = column
                column[:] = [self.exclusive_or(a, b)]
                columns[bit + 1].append(self.conjunction(a, b))
            result.append(column[0] if column else False)
        # The final carry must be false because maximum < 2**len(result).
        for carry in columns[maximum.bit_length()]:
            self.clause(negate(carry))
        value = tuple(result)
        self.sums[weights] = value
        return value

    def at_most(self, literals, bound, guard=None):
        if bound >= len(literals):
            return
        prefix = [] if guard is None else [-guard]
        if bound < 0:
            self.clause(*prefix)
            return
        bits = self.sum_bits(literals)
        # Forbid the first differing bit being one where the bound has zero.
        for index in reversed(range(len(bits))):
            if bound >> index & 1:
                prefix.append(negate(bits[index]))
            else:
                self.clause(*prefix, negate(bits[index]))
                prefix.append(bits[index])


def export_cnf(path, *, progress=True):
    start = monotonic()
    model, fingerprint = record_formula()
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + '.partial')
    count = 0
    with temporary.open('w+', encoding='ascii', newline='\n') as stream:
        stream.write(' ' * 79 + '\n')

        def emit(clause):
            nonlocal count
            stream.write(' '.join(map(str, clause)) + ' 0\n')
            count += 1

        for clause in model.cnf:
            emit(clause)
        encoder = BinarySums(model.variables.top, emit)
        for index, (literals, bound, guard) in enumerate(model.cardinalities, 1):
            encoder.at_most(literals, bound, guard)
            if progress and index % 1000 == 0:
                print(f'Encoded {index}/{len(model.cardinalities)} cardinalities; '
                      f'{encoder.top} variables, {count} clauses', flush=True)
        header = f'p cnf {encoder.top} {count}'
        if len(header) > 79:
            raise ValueError('DIMACS header exceeds its reserved space')
        stream.seek(0)
        stream.write(header.ljust(79) + '\n')
    temporary.replace(path)
    result = {
        'profile': 'unrestricted-fourteen-eight-spoke-highs',
        'support_count_bound': None,
        'normalized_first_support': 5462,
        'native_formula': fingerprint,
        'encoding': 'shared-equivalent-binary-adder-v1',
        'cnf': {
            'path': path.name,
            'variables': encoder.top,
            'clauses': count,
            'bytes': path.stat().st_size,
            'sha256': file_hash(path),
        },
        'shared_sums': len(encoder.sums),
        'shared_gates': len(encoder.gates),
        'export_seconds': monotonic() - start,
    }
    if any(result['cnf'][key] != value for key, value in EXPECTED_CNF.items()):
        raise ValueError('The exported ordinary CNF differs from the pinned unrestricted instance')
    return result


def self_test():
    """Existential SAT checks against arithmetic, including repeated/signed literals."""
    cases = [(), (1,), (1, 2, 3, 4, 5), (1, 1, 2, -3, 4),
             (1, -1, 2, 2, -2, 3), (1,) * 5 + (-2,) * 3 + (3,) * 7,
             (1, 2, 3, 4, 5, 6, 7, 8)]
    checked = 0
    for literals in cases:
        n = max(map(abs, literals), default=0)
        for bound in range(-1, len(literals) + 2):
            for guard in (None, n + 1, -(n + 1)):
                clauses = []
                encoder = BinarySums(n + 1, clauses.append)
                encoder.at_most(literals, bound, guard)
                with Solver(name='cadical195', bootstrap_with=clauses) as solver:
                    for values in product((False, True), repeat=n + 1):
                        assumptions = [i + 1 if value else -(i + 1) for i, value in enumerate(values)]
                        count = sum(values[abs(lit) - 1] == (lit > 0) for lit in literals)
                        enabled = guard is None or values[abs(guard) - 1] == (guard > 0)
                        expected = not enabled or count <= bound
                        if solver.solve(assumptions=assumptions) != expected:
                            raise AssertionError((literals, bound, guard, values, expected))
                        checked += 1
    # Different bounds and guards on one cached sum must compose correctly.
    clauses = []
    encoder = BinarySums(7, clauses.append)
    constraints = [((1, 1, -2, 3, 4), 2, 6), ((4, 3, -2, 1, 1), 3, -7),
                   ((1, -1, 3, 4, 5), 2, None)]
    for literals, bound, guard in constraints:
        encoder.at_most(literals, bound, guard)
    if len(encoder.sums) != 2:
        raise AssertionError('Equal literal multisets did not share a counter')
    with Solver(name='cadical195', bootstrap_with=clauses) as solver:
        for values in product((False, True), repeat=7):
            expected = all(guard is not None and values[abs(guard) - 1] != (guard > 0)
                           or sum(values[abs(lit) - 1] == (lit > 0) for lit in literals) <= bound
                           for literals, bound, guard in constraints)
            assumptions = [i + 1 if value else -(i + 1) for i, value in enumerate(values)]
            if solver.solve(assumptions=assumptions) != expected:
                raise AssertionError(('shared sums', values, expected))
            checked += 1
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cnf', type=Path, help='Export the exact unrestricted formula.')
    parser.add_argument('--self-test', action='store_true', help='Check encoding against finite arithmetic.')
    args = parser.parse_args()
    if args.self_test:
        print(f'Binary-sum encoding passed {self_test()} arithmetic assignments', flush=True)
    if args.cnf is not None:
        report = export_cnf(args.cnf)
        metadata = args.cnf.with_suffix('.export.json')
        metadata.write_text(json.dumps(report, indent=2) + '\n')
        print(json.dumps(report, indent=2), flush=True)
    if not args.self_test and args.cnf is None:
        parser.error('Choose --self-test, --cnf, or both')


if __name__ == '__main__':
    main()
