"""Optional second integer evaluation of the incidence certificates.

Python 3.11+, NumPy and SciPy. Run in the H37 directory. The main replay
does not need this file or these packages. No optimisation is performed.
"""
import gzip
import json
from concurrent.futures import ProcessPoolExecutor

import numpy as np
from scipy.sparse import csr_matrix

import Replay
import Contact
import Join
import Stars


def evaluate(system, proposals):
    columns, labels, equalities, rhs = system
    index = {k: i for i, k in enumerate(labels)}
    assert len(index) == len(labels)
    offsets = [0]
    indices, values = [], []
    norm = 0
    for col in columns:
        norm = max(norm, sum(map(abs, col.values())))
        indices.extend(index[k] for k in col)
        values.extend(col.values())
        offsets.append(len(values))
    assert all(type(x) is int and abs(x) < 2**63 for x in values)
    matrix = csr_matrix((np.array(values, dtype=np.int64), indices, offsets),
                        shape=(len(columns), len(labels)))
    lines = []
    for p in proposals:
        assert len(p) == len(index) and all(type(x) is int for x in p)
        assert all(x <= 0 for x in p[equalities:])
        # Also bounds every partial sum, independent of summation order.
        assert max(1, norm) * max(map(abs, p)) < 2**63
        minimum = int((matrix @ np.array(p, dtype=np.int64)).min())
        fixed = sum(v * p[index[k]] for k, v in rhs.items())
        lines.append((fixed + 20000 * max(0, -minimum),
                      *(p[index[k]] for k in Contact.knobs)))
    return lines


def read(name):
    result = {}
    with gzip.open(Replay.here / (name + '.json.gz')) as stream:
        for group, proposals in json.load(stream):
            if not proposals:
                continue
            if name == 'Contact':
                system = Contact.system(group)
            elif len(group) == 8:
                system = Stars.build(*group[:5], t11=True, tight=group[5:],
                                     closure=name == 'Omit')
            else:
                system = Stars.build(*group, t11=name == 'T11')
            assert tuple(group) not in result
            result[tuple(group)] = evaluate(system, proposals)
    print(name, len(result), flush=True)
    return name, result


if __name__ == '__main__':
    layers = ('Stars', 'Contact', 'Split', 'Individual', 'Omit', 'T11', 'Tight', 'Endpoint')
    with ProcessPoolExecutor(max_workers=3) as pool:
        tables = dict(pool.map(read, layers))

    def selected(group, points, _):
        for pt in points:
            if all(sum(x*y for x, y in zip(pt, line[1:], strict=True)) >= -line[0]
                   for line in tables['Contact'][group]):
                yield pt

    Join.allowed = selected
    Stars.prices = lambda name: tables[name.split('.')[0]]
    history, residual, removed, stages = Replay.verify()
    for filename, data in Replay.outputs(history, residual, removed, stages).items():
        assert data == (Replay.here / filename).read_bytes(), filename
    Replay.audit_files(history)
    print('Sparse integer cross-check passed.')
