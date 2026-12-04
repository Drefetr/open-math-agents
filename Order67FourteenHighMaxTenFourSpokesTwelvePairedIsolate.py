"""Centered unattached T cuts: four marks, one pair, isolate and daughter."""

import argparse
import json
from collections import Counter
from pathlib import Path
from time import perf_counter

import Order67FourteenHighMaxTenFourSpokesOneIsolateDistinct as cuts
from Order67FourteenHighMaxTenElevenEightSpokes import explicit_adjacency
from Order67FourteenHighSixXSevenUsedGradeTen import canonical, mask
from Order67TerminalScreen import independent_masks, vertices
from order67_ten_eight_replay.projection import has_high_family

T = (3, 7)
D = (4, 6)
R = (2, 7)
P = (3, 6)
SOURCE = 4
MATE = 5
W = (1 << 10) - 1
FULL = (1 << 14) - 1
DAUGHTER = 10
PAIR = (11, 12)
ISOLATE = 13
MARKS = FULL ^ W
GOOD = ((9, 7), (10, 6), (10, 7))
TYPES = {
    "4T": (T, T, T, T),
    "3T+D": (T, T, T, D),
    "3T+R": (T, T, T, R),
    "3T+P": (T, T, T, P),
    "2T+D+R": (T, T, D, R),
}


def specs(profile):
    types = TYPES[profile]
    for special in range(6, 10) if profile in ("4T", "3T+D") else (None,):
        for shortage in (5, 6, 7, 8, 9) if profile == "3T+R" else (None,):
            counts = {i: 2 for i in range(5, 10)}
            if profile == "4T":
                counts[5] = 1
                counts[special] = 3
            elif profile == "3T+D":
                counts[special] = 3
            elif profile == "3T+R":
                counts[shortage] = 1
            right = (3, counts[5] - 1, *(counts[i] for i in range(6, 10)))
            yield types, right


def graphs(profile, counts, limit):
    keys = set()
    graphkeys = set()
    accepted = 0
    for types, right in specs(profile):
        left = tuple(h for h, c in types)
        colors = tuple(
            (i == SOURCE, i == MATE, types[i][1] if i < 4 else 0) for i in range(10)
        )
        for cut in cuts.cut_graphs(left, right):
            counts["labeled cuts"] += 1
            if any(
                c == 7 and h == 3 and (cut[i] & (1 << MATE))
                for i, (h, c) in enumerate(types)
            ):
                counts["T-mate edge pruned"] += 1
                continue
            key = canonical(cut, labels=colors)
            if key in keys:
                continue
            keys.add(key)
            counts["cut orbits"] += 1
            for graph in cuts.completions(cut, 4, SOURCE):
                counts["completions"] += 1
                gkey = canonical(graph, labels=colors)
                if gkey in graphkeys:
                    continue
                graphkeys.add(gkey)
                counts["rooted graphs"] += 1
                yield graph, types
                accepted += 1
                if limit and accepted >= limit:
                    return


def t_rows(adj, graph, caps, source, root, force):
    marks = (1 << DAUGHTER) | (1 << ISOLATE)
    out = []
    for Wset in independent_masks(graph, W):
        if Wset.bit_count() != 4 or Wset & (1 << MATE) or Wset & (1 << source):
            continue
        if adj[source] & W & ~Wset:
            continue
        if adj[source] & MARKS & ~(marks | (1 << PAIR[0]) | (1 << PAIR[1])):
            continue
        grade = sum(graph[i].bit_count() + caps[i] for i in vertices(Wset))
        deficit = sum(8 - caps[i] for i in vertices(Wset))
        if grade < 39 or deficit > 5:
            continue
        for endpoint in PAIR:
            S = Wset | marks | (1 << endpoint)
            if adj[source] & ~S or force and S != root:
                continue
            omitted = FULL ^ S ^ (1 << source)
            crossing = [(adj[i] & S).bit_count() for i in vertices(omitted)]
            cost = deficit + sum(max(0, 2 - x) for x in crossing)
            surplus = (26 + grade) - 65 - sum(max(0, x - 2) for x in crossing)
            if cost <= 6 and surplus >= 0:
                out.append((S, 12, 5, surplus, 2))
    return tuple(out)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--profile", choices=tuple(TYPES), required=True)
    parser.add_argument("--limit", type=int, default=0)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    counts = Counter()
    stages = Counter()
    start = perf_counter()
    output = args.output
    with output.open("w", encoding="utf8") as out:
        for index, (graph, types) in enumerate(
            graphs(args.profile, counts, args.limit)
        ):
            stages["rooted"] += 1
            adj = explicit_adjacency(
                graph, tuple(int(i == MATE) for i in range(10)), 1
            ) + (0,)
            degrees = tuple(row.bit_count() for row in adj[:10])
            fixed = {**{i: c for i, (h, c) in enumerate(types)}, SOURCE: 7}
            caps = tuple(fixed.get(i, min(7, 10 - h)) for i, h in enumerate(degrees))
            caps = tuple(
                min(c, 6)
                if i != MATE and degrees[i] == 3 and graph[i] & (1 << MATE)
                else c
                for i, c in enumerate(caps)
            )
            if any(degrees[i] != h for i, (h, c) in enumerate(types)):
                raise AssertionError(("type degrees", graph, types, degrees))
            while True:
                eligible = [
                    i
                    for i in range(10)
                    if i != MATE and (degrees[i], caps[i]) == (3, 7)
                ]
                if len(eligible) < 6:
                    stages["fewer than six possible T"] += 1
                    break
                rows = {
                    i: t_rows(
                        adj,
                        graph,
                        caps,
                        i,
                        (15 | (1 << 10) | (1 << 11) | (1 << 13)),
                        i == SOURCE,
                    )
                    for i in range(10)
                    if (degrees[i], caps[i]) == (3, 7)
                }
                if any(not rows[i] for i in rows if i in fixed):
                    stages["missing fixed T"] += 1
                    break
                drop = tuple(i for i, r in rows.items() if not r)
                if not drop:
                    break
                caps = tuple(6 if i in drop else c for i, c in enumerate(caps))
            if (
                len(
                    [
                        i
                        for i in range(10)
                        if i != MATE and (degrees[i], caps[i]) == (3, 7)
                    ]
                )
                < 6
            ):
                continue
            if any(not rows[i] for i in rows if i in fixed):
                continue
            stages["T upper survived"] += 1
            good = MARKS | mask(
                i for i, (h, c) in enumerate(zip(degrees, caps)) if (h + c, c) in GOOD
            )
            fixedrows = {i: r for i, r in rows.items() if i in fixed}
            if not has_high_family(fixedrows, good):
                stages["no fixed T family"] += 1
                continue
            stages["centered T family"] += 1
            item = {
                "profile": args.profile,
                "index": index,
                "graph": graph,
                "types": types,
                "caps": caps,
            }
            print(json.dumps(item), file=out, flush=True)
            print("SURVIVOR", json.dumps(item), flush=True)
        print(
            json.dumps(
                {
                    "profile": args.profile,
                    "counts": counts,
                    "stages": stages,
                    "seconds": round(perf_counter() - start, 2),
                }
            ),
            file=out,
            flush=True,
        )
    print(
        "DONE",
        args.profile,
        dict(counts),
        dict(stages),
        "seconds",
        round(perf_counter() - start, 2),
        flush=True,
    )
    return int(stages["centered T family"] != 0)


if __name__ == "__main__":
    raise SystemExit(main())
