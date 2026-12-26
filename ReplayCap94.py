"""Exact replay of the order-94 certificates, with no optimiser or third-party packages.

Run python -B ReplayCap94.py. The Lean proof checks the data independently.
"""
from ast import literal_eval
from fractions import Fraction
import re

from ReplayCap14Direct import ROOT, check_line, literal
from ReplayCap15Direct import patterns, repair, terms


def read(name):
    return (ROOT / "Cap94" / (name + ".lean")).read_text(encoding="utf-8")


def parse(text):
    return literal_eval(text.strip().replace("⟨", "(").replace("⟩", ")"))


def link_shapes():
    source = (ROOT / "order67_lean/lowerdensity/SmallData.lean").read_text(encoding="utf-8")
    charts = [parse(rows) for rows in re.findall(r"def link\d+ : Case := ⟨(\[.*?\]),", source)]
    shapes = [r for r in charts if len(r) == 8]
    assert len(shapes) == 7
    tests = exceptional_masks = 0
    for r in shapes:
        mass = sum(x.bit_count() for x in r)
        assert mass <= 24
        cuts = []
        for mask in range(256):
            exits = [(r[i] & ~mask).bit_count() if mask >> i & 1 else 0 for i in range(8)]
            cuts.append(exits)
            light = [x for i, x in enumerate(r) if not (mask >> i & 1)]
            if all(x.bit_count() <= 3 and (x & ~mask).bit_count() <= 1 for x in light):
                assert mass <= 16+2*mask.bit_count()
                if mask.bit_count() == 2:
                    assert any(x.bit_count() >= 4 for i, x in enumerate(r) if mask >> i & 1)
        for sources in range(256):
            if sources.bit_count() >= 4:
                continue
            # A successful response to every selection would have empty
            # intersection. The first test permits singletons.
            for exceptional in range(-1, 8):
                shared = 255
                responses = []
                for z, exits in enumerate(cuts):
                    if z.bit_count() < (1 if exceptional == -1 else 2):
                        continue
                    if all(load == 0 or (sources >> i & 1 and
                           (load <= 1 or (load == 2 and exceptional >= 0 and
                            (i == exceptional or sources.bit_count() <= 2))))
                           for i, load in enumerate(exits)):
                        shared &= z
                        responses.append(z)
                if not shared:
                    assert exceptional >= 0 and sources.bit_count() == 3
                    assert any(sources >> i & 1 and
                               all(z >> i & 1 or z.bit_count() >= 7 for z in responses)
                               for i in range(8))
                    exceptional_masks += 1
                tests += 1
    assert exceptional_masks == 4
    print(f"{len(shapes)} light links, 256 heavy masks each, {tests} source and exit checks, "
          f"{exceptional_masks} forced seven-position responses")


def witness_counts():
    # At order 23 the exterior bound and the two degree-incidence counts
    # apply with maximum degree ten. The excess must be even.
    for tens in range(24):
        for lights in range(24-tens):
            excess = 23+tens-lights
            if excess % 2 or 11*excess+3*tens > 299:
                continue
            assert 4*lights > 3*tens or 3*(23-tens) > 10*tens
    # At order 24 the top degree is eleven in the putative 107-edge case.
    # Count all fee transfers, allowing every ten four clients and every
    # eleven six clients. The degree-nine alternatives must stay separate.
    trials = 0
    for tens in range(25):
        for elevens in range(25-tens):
            for nines in range(25-tens-elevens):
                lights = 24-nines-tens-elevens
                excess = nines+2*tens+3*elevens
                if excess % 2 or excess >= 24:
                    continue
                trials += 1
                assert (23 if nines >= 5 else 24)*lights > 28*tens+54*elevens
    print(f"Order 23 degree counts infeasible, {trials} order 24 counts below excess 24 infeasible")


def seed_tables(source):
    core = "order67_lean/comparisonfloors/Core"
    tables = {12: literal(core, "core12"), 13: literal(core, "core13"),
              14: [None]*69, 15: [None]*85}
    for cap, rows in (
        (13, literal("GeneralCap14CoreBandGraph", "extension")),
        (14, literal("GeneralCap15Endpoint", "early") + literal("GeneralCap14Endpoint", "edgeLine")),
        (15, literal("GeneralCap15Endpoint", "terminal")[:9]),
    ):
        for row in rows:
            check_line(len(tables[cap]), row, cap, tables[cap-1])
            tables[cap].append(row[0])
    for cap, start in enumerate((40, 54, 69, 85), 12):
        block = source.split(f"| {cap} => ", 1)[1]
        values, index = block.split("][", 1)
        assert parse(values + "]") == tables[cap][start:]
        assert index.startswith(f"min m {len(tables[cap])-1} - {start}]")
    return tables


def comparisons():
    source = read("TaggedData")
    floors = seed_tables(source)

    def floor(cap, order):
        assert order >= (40, 54, 69, 85)[cap-12]
        return floors[cap][min(order, len(floors[cap])-1)]

    roots = []
    count = cases = 0
    for k in range(9):
        m = 93-k
        block = source.split(f"def tree{k} : Certificate :=", 1)[1].split("theorem", 1)[0]
        root, middle, bottom = parse(block)
        # At cap 12 there is only the established floor.
        child = (0, 0, 0, 0)
        intercept = {}
        for cap, layer, orders in ((13, bottom, range(m-31, m-1)),
                                   (14, middle, range(m-16, m)),
                                   (15, root, range(m, m+1))):
            (p, b, c, t), lo, rows = layer
            pc, bc, cc, tc = child
            assert (lo, len(rows)) == (orders.start, len(orders))
            nxt = {}
            for n, (z, r, h, w) in zip(orders, rows):
                assert r >= pc and w >= 0
                count += 1
                slack = []
                for d in range(cap+1):
                    v = n-d-1
                    value = (0 if cap == 13 else intercept[v]) + (r-pc)*floor(cap-1, v)
                    # Unlike the Lean endpoint proof, try every integer tagged degree.
                    for is_tagged in (0, 1):
                        for a in range(d+1):
                            regular = 2*(r*d*d + value + cc*d*a - h*a) - (n*r-p+w)*d
                            tagged = bc*v + cc*d*(d-n) + tc*a*(2*d-n) - b + (c+h)*d + t*a
                            slack.append(n*(regular+2*is_tagged*tagged) + 2*(w*floor(cap, n)-z))
                            cases += 1
                assert 0 <= min(slack) <= 1, (k, cap, n, min(slack))
                nxt[n] = z
            child, intercept = layer[0], nxt
        assert p > 0 and c >= 0 and t >= 0
        roots.append((p, b, c, t, intercept[m]))
    print(f"{count} tagged rows checked on {cases} degree and membership cases")
    return roots


def host_terms(s, d, b, m, a, q, live):
    width, reserve, tri, reverse, first, energy, bare, mark = terms(s, d, b, m, a, q, live)
    # The shared replay prices the active charge at order 95.
    # There are 93-d non-neighbours at order 94, one fewer.
    tri += 4*live
    h, r, e = b-a, m-q, a+q
    bare_price = 2*a - 2*(a == 0)
    supply = h*max(0, bare_price + (2 if live else -4)) + r*(2*a+q)
    need = 0 if live else max(0, 4*(s-e)+q-repair(d, b)+2*a-4*h)
    room = 0 if not live else {8: 15, 9: 13, 10: 10, 11: 6, 12: 1}.get(e, 0) + 2*s-48-(e-8)*e
    return width, reserve, a*live, tri, reverse, first, supply-need, room, energy, bare, mark


def cuts():
    source = read("CutData")
    patterns15 = list(patterns())
    assert len(patterns15) == 3966
    prices = {}
    for kind, limits in (("width", range(24, 42)), ("depth", range(32, 49))):
        for s in limits:
            row = source.split(f"def {kind}{s} : CutPrice :=", 1)[1].split("theorem", 1)[0]
            price = parse(row)
            assert price[0] == s and len(price) == 14 and min(price[4:9]) >= 0
            best = [[], []]
            for args in patterns15:
                values = host_terms(s, *args)
                best[args[-1]].append(sum(c*x for c, x in zip(price[1:-2], values, strict=True)))
            assert (max(best[1]), max(best[0])) == price[-2:], (s, kind)
            prices[kind, s] = price
    print(f"{len(prices)} cut prices checked on all {len(patterns15)} patterns")
    return prices


def incidence_gain(row, s):
    # Diagnostic only. Hold the other prices fixed, remove the new
    # incidence term and recompute the two row maxima independently.
    prices = list(row[1:-2])
    prices[6] = 0
    groups = [[], []]
    for args in patterns():
        vals = host_terms(s, *args)
        groups[args[-1]].append(sum(c*x for c, x in zip(prices, vals, strict=True)))
    change = (max(groups[1])-row[-2])*s + (max(groups[0])-row[-1])*(94-s)
    return Fraction(change, row[1])


def bonus(b, k):
    value = 2*b
    for i in range(1, k+1):
        value = ((24+i)*value+46*(b+8*i)) // (23+i)
    return value


def upper(row, s, k):
    return (row[-2]*s + row[-1]*(94-s) + 2*row[8]*s*(s-row[0])
            - 3*row[4]*(16+8*k))


def endpoints(roots, prices):
    depth = []
    for s in range(32, 95):
        row = prices["depth", min(s, 48)]
        assert row[0] <= s and row[1:4] == (0, 0, 0) and row[9] > 0
        k, energy = (7, 76) if s == 32 else (9, 88)
        depth.append((energy - Fraction(upper(row, s, k), row[9]), s))
    assert min(depth)[0] > 0
    print(f"{len(depth)} depth rows, least slack and support", min(depth))
    all_rows = []
    for k, (p, b, c, t, z) in enumerate(roots):
        j, length = k+1, k+24
        margins = []
        for s in range(length, 95):
            if s == 32 and k > 6:
                continue
            beta = {24: 24, 25: 20, 26: 18, 27: 18}.get(s-k, 16)
            row = prices["width", min(s, 41)]
            assert row[0] <= s and row[1] > 0
            # Work in rational units of host width instead of comparing
            # integer cross products as in Cap94/Gate.lean.
            reserve = Fraction(row[2], row[1]) - Fraction(2*j*(p+c), length*p)
            internal = Fraction(row[3], row[1]) - Fraction(4*t, p)
            energy = Fraction(row[9], row[1]) + 2*reserve - Fraction(2*(t-c), p)
            assert min(reserve, internal, energy) >= 0
            base = 4*(z+b*(s-j)) - 2*c*(22*s-8*j) - 2*t*(8*s-16*j)
            target = Fraction(base+44*j*(p+c), p) + Fraction((p+c)*bonus(beta, k), length*p)
            diff = target + energy*(beta+8*k) - Fraction(upper(row, s, k), row[1])
            assert diff > 0, (s, k, diff)
            if (s, k) == (33, 5):
                no_incidence = diff - incidence_gain(row, s)
                assert no_incidence < 0
                print(f"Same prices without the incidence term at (33,5): {float(no_incidence):.9f}")
            margins.append((diff, s))
        all_rows.extend(margins)
        gap, support = min(margins)
        print(f"k={k}  supports={len(margins)}  least margin={float(gap):.9f} at s={support}")
    assert len(all_rows) == 601
    print(f"{len(all_rows)} endpoints, exact weakest margin and support", min(all_rows))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Re-run without -O so the arithmetic assertions are enabled")
    link_shapes()
    witness_counts()
    endpoints(comparisons(), cuts())
