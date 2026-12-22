"""Independently check fixed-terminal low certificates with integer arithmetic."""

import json
from pathlib import Path
from sys import argv


ALL = (1 << 14) - 1
FLOOR = {9: 52, 10: 63, 11: 74, 12: 84, 13: 95}


def members(mask):
    return (v for v in range(14) if mask >> v & 1)


def excess(number):
    return max(0, number - 2)


def options(model, mark, high_supports):
    c, b, adj = (model[key] for key in ("c", "b", "adj"))
    for support in high_supports:
        if support >> mark & 1:
            continue
        chosen = tuple(members(support))
        outside = tuple(v for v in members(ALL ^ support) if v != mark)
        t = len(chosen)
        h = adj[mark].bit_count()
        k = (adj[mark] & support).bit_count()
        lost = h - k
        upper = 10 if 0 < mark < 9 and b[mark] == 10 and c[mark] == 6 else 13
        raw_high = sum(b[v] for v in chosen)
        delta = sum(8 - c[v] for v in chosen)
        ordinary = sum(13 - model["ord"][v] + model["pure"][v] for v in chosen)
        hh = {v: (adj[v] & support).bit_count() for v in outside}
        outside_excess = sum(excess(number) for number in hh.values())
        shortage = sum(max(0, 2 - number) for number in hh.values())
        saturated = sum(1 << v for v, number in hh.items() if number >= 2)
        for n in range(max(9, t, b[mark] + lost), upper + 1):
            moves = n - b[mark]
            r = max(0, c[mark] - moves + lost)
            if t > h + 2 * moves - lost or t + r > n:
                continue
            known_excess = outside_excess + excess(k + r)
            if ordinary + known_excess > 17 * n - 134:
                continue
            slack = raw_high + 5 * (n - t) - FLOOR[n] - known_excess
            if slack < 0:
                continue
            budget = 5 * n + 28 + t - r - delta - FLOOR[n]
            if shortage > budget:
                continue
            yield (support, n, r, slack, saturated, max(0, r - budget))


def linear_rows(model):
    adj = model["adj"]
    supports = [m for m in range(ALL + 1)
                if all(not (adj[v] & m) for v in members(m))]
    patterns = [m for m in supports if m.bit_count() <= 5]
    index = {m: i for i, m in enumerate(patterns)}
    names, lhs, rhs = [], [], []

    def add(name, coeff, bound):
        names.append(name)
        lhs.append(coeff)
        rhs.append(bound)

    def equal(name, coeff, bound):
        add(name + "-upper", coeff, bound)
        add(name + "-lower", {i: -x for i, x in coeff.items()}, -bound)

    equal("low-count", dict.fromkeys(range(len(patterns)), 1), 53)
    for v, c in enumerate(model["c"]):
        equal(f"c-{v}", {i: 1 for i, m in enumerate(patterns) if m >> v & 1}, c)
        if model["F"][v]:
            add(f"exclusive-{v}", {index[1 << v]: -1}, -model["F"][v])
    for mark in range(1, 14):
        if model["b"][mark] < 7:
            continue
        choices = list(options(model, mark, supports))
        if len(choices) != 1:
            continue
        support, n, r, slack, saturated, f = choices[0]
        overfill = {i: excess((m & support).bit_count()) for i, m in enumerate(patterns)
                    if (m & support).bit_count() > 2}
        if overfill:
            add(f"overfill-{mark}-{support}", overfill, slack)
        if r > slack:
            allowed = {i: -1 for i, m in enumerate(patterns)
                       if m >> mark & 1 and not m & (support | saturated)}
            add(f"retained-{mark}-{support}", allowed, slack - r)
        if f > model["F"][mark]:
            add(f"fixed-exclusive-{mark}-{support}", {index[1 << mark]: -1}, -f)
    return names, lhs, rhs, len(patterns)


def verify(lhs, rhs, length, weights):
    combined = [0] * length
    bound = 0
    for i, weight in weights.items():
        assert weight > 0
        for variable, coeff in lhs[i].items():
            combined[variable] += weight * coeff
        bound += weight * rhs[i]
    assert bound < 0 and min(combined) >= 0
    return bound



def main():
    here = Path(__file__).parent
    models = json.loads(Path(argv[1]).read_text(encoding="utf-8"))
    certs = json.loads((here / "order67_fourteen_high_thirteen_three_spoke_certificates.json").read_text(encoding="utf-8"))
    assert len(models) == len(certs) == 9
    bounds = []
    for model, certificate in zip(models, certs, strict=True):
        names, lhs, rhs, length = linear_rows(model)
        weights = {names.index(name): weight for name, weight in certificate["weights"].items()}
        assert all(isinstance(weight, int) for weight in weights.values())
        bound = verify(lhs, rhs, length, weights)
        assert bound == certificate["negative_bound"]
        bounds.append(bound)
    assert bounds == [-28, -24, -24, -24, -16, -11, -12, -13, -11]
    print(f"Verified contradicting nonpositive upper bounds: {bounds}")


if __name__ == "__main__":
    main()
