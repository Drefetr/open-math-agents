"""Check the five disjoint-low certificates using only integer counts."""

import json
import sys
from pathlib import Path


ALL = (1 << 14) - 1
FLOOR = {9: 52, 10: 63, 11: 74}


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
        upper = 10 if 0 < mark < 9 and b[mark] == 10 and c[mark] == 6 else 11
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



def check(model, certificate):
    adj = model["adj"]
    supports = [m for m in range(ALL + 1) if all(not (adj[v] & m) for v in members(m))]
    patterns = [m for m in supports if m.bit_count() <= 5]
    weights = certificate["weights"]
    assert all(weight == 1 for weight in weights.values())
    assert weights.get("low-count-upper") == 1
    classes = []
    for name in weights:
        if name == "low-count-upper":
            continue
        terms = name.split("-")
        v = int(terms[1])
        if terms[0] == "c":
            assert terms[2] == "lower"
            classes.append((model["c"][v], {m for m in patterns if m >> v & 1}))
        elif terms[0] == "exclusive":
            assert len(terms) == 2
            classes.append((model["F"][v], {1 << v}))
        else:
            assert terms[0] == "retained"
            choices = list(options(model, v, supports))
            assert len(choices) == 1
            support, _, r, slack, saturated, _ = choices[0]
            assert str(support) == terms[2] and r > slack
            classes.append((r - slack, {m for m in patterns
                                       if m >> v & 1 and not m & (support | saturated)}))
    claimed = set()
    demand = 0
    for lower, allowed in classes:
        assert not claimed & allowed
        claimed |= allowed
        demand += lower
    assert 53 - demand == certificate["negative_bound"] < 0
    return demand


def main():
    models = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
    certificate_file = Path(__file__).with_name("order67_fourteen_high_eleven_three_spoke_certificates.json")
    certs = json.loads(certificate_file.read_text(encoding="utf-8"))
    assert len(models) == len(certs) == 5
    demands = [check(model, cert) for model, cert in zip(models, certs, strict=True)]
    assert demands == [69, 64, 65, 66, 64]
    print(f"Verified disjoint low demands: {demands} > 53")


if __name__ == "__main__":
    main()
