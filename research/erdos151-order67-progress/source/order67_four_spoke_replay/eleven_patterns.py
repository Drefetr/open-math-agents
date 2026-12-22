"""Generate necessary bare-low pattern inequalities for the bare-eleven residual."""

from pathlib import Path
from importlib.util import module_from_spec, spec_from_file_location
from argparse import ArgumentParser
import json
import sys


BASE = Path(__file__).with_name('eleven_low.py')
SPEC = spec_from_file_location('four_spoke_low_options', BASE)
LOW = module_from_spec(SPEC)
sys.modules[SPEC.name] = LOW
SPEC.loader.exec_module(LOW)


def constraints(record):
    p = LOW.Projection(record)
    (result, exclusive), options = p.check()
    assert result == 'pass' and exclusive == record['F']
    patterns = [mask for mask in LOW.independent_masks(p.adj) if mask.bit_count() <= 5]
    number = {m: i for i, m in enumerate(patterns)}
    rows = {}
    optional = {}

    def counts(select, coeff=1):
        return {i: coeff for i, mask in enumerate(patterns) if select(mask)}

    def equal(name, selected, value):
        rows[name + '-upper'] = (counts(selected), value)
        rows[name + '-lower'] = (counts(selected, -1), -value)

    equal('low-size', lambda m: True, 53)
    for v, c in enumerate(p.c):
        equal(f'degree-{v}', lambda m: m & (1 << v), c)
        if exclusive[v]:
            rows[f'exclusive-{v}'] = ({number[1 << v]: -1}, -exclusive[v])

    def term(v, o):
        real = {}
        vbit = 1 << v
        prefix = f'{v}-{o.n}-{o.mask}'
        full_raw = o.raw
        overfill = {i: (m & o.mask).bit_count() - 2
                    for i, m in enumerate(patterns) if (m & o.mask).bit_count() > 2}
        real[f'overfill-{prefix}'] = (overfill, full_raw)
        retained = counts(lambda m: m & vbit and not m & o.mask, -1)
        real[f'retain-{prefix}'] = (retained, -o.r)
        others = (LOW.ALL ^ o.mask) & ~vbit
        saturated = sum(1 << w for w in LOW.vertices(others) if (p.adj[w] & o.mask).bit_count() >= 2)
        subsets = {saturated, others, *(1 << w for w in LOW.vertices(others))} - {0}
        if v == 0:
            s = others
            while s:
                subsets.add(s)
                s = (s - 1) & others
        for s in sorted(subsets):
            free = sum(max(0, 2 - (p.adj[w] & o.mask).bit_count()) for w in LOW.vertices(s))
            good = counts(lambda m: m & vbit and not m & (o.mask | s), -1)
            combo = dict(overfill)
            for i, k in good.items():
                combo[i] = combo.get(i, 0) + k
            real[f'saturate-{prefix}-{s}'] = (combo, full_raw + free - o.r)
            overlap = {i: (m & s).bit_count()
                       for i, m in enumerate(patterns) if m & vbit and m & s}
            contacts = dict(overfill)
            for i, k in overlap.items():
                contacts[i] = contacts.get(i, 0) + k
            allowed_unretained = (p.c[v] - o.r) * min(4, s.bit_count())
            real[f'contact-{prefix}-{s}'] = (contacts, full_raw + free + allowed_unretained)
            if s == others:
                real[f'cap-contact-{prefix}'] = (overlap, o.capped + allowed_unretained)
        if o.f > exclusive[v]:
            real[f'exclusive-{prefix}'] = ({number[vbit]: -1}, -o.f)

        moves = o.n - p.b[v]
        added = o.mask & ~p.adj[v]
        # Maximal new high count forces each move to be a low-spoke pair swap.
        if moves and not p.adj[v] & ~o.mask and added.bit_count() == 2 * moves:
            assert o.r == p.c[v] - moves
            good_added = sum(1 << w for w in LOW.vertices(added) if w in p.low_good)
            if good_added == added:
                real[f'losses-{prefix}'] = (counts(lambda m: m & vbit and m & added, -1), -moves)
            if moves == 1 and good_added:
                required = good_added | vbit
                real[f'pair-{prefix}'] = (counts(lambda m: m & required == required, -1), -1)
            elif moves > 1:
                for w in LOW.vertices(good_added):
                    required = (1 << w) | vbit
                    real[f'share-{prefix}-{w}'] = (counts(lambda m: m & required == required, -1), -1)
        return real

    for v, choices in options.items():
        families = [term(v, o) for o in choices]
        if len(choices) == 1:
            rows.update(families[0])
            continue
        pairs = [next((s for name, s in f.items() if name.startswith('pair-')), None) for f in families]
        if all(pairs):
            union = {i: -1 for coeff, _ in pairs for i in coeff}
            rows[f'one-of-pairs-{v}'] = (union, -1)
        optional[v] = families
    return patterns, rows, optional


def verify(rows, variables, witness):
    lhs = [0] * variables
    rhs = 0
    for name, k in witness.items():
        assert isinstance(k, int) and k > 0
        coeff, bound = rows[name]
        for i, a in coeff.items():
            lhs[i] += k * a
        rhs += k * bound
    assert rhs < 0 and min(lhs) >= 0
    return rhs


def main():
    parser = ArgumentParser()
    parser.add_argument('input', type=Path)
    parser.add_argument('proof', type=Path)
    args = parser.parse_args()
    records = json.loads(args.input.read_text(encoding='utf-8'))
    saved = json.loads(args.proof.read_text(encoding='utf-8'))
    assert len(records) == len(saved) == 5 and all(saved)
    bounds = []
    for record, weights in zip(records, saved):
        patterns, rows, _ = constraints(record)
        bounds.append(verify(rows, len(patterns), weights))
    print(json.dumps({'verified': len(bounds), 'rhs': bounds}))


if __name__ == '__main__':
    main()
