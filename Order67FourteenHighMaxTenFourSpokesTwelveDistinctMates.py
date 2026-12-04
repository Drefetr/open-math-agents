"""Smaller centered cuts for four distinct daughter mates at independence twelve."""

import argparse
import json
from collections import Counter
from pathlib import Path
from time import perf_counter


import Order67FourteenHighMaxTenFourSpokesDistinctMates as source
import Order67FourteenHighMaxTenFourSpokesTwelveAttachedDoubleMate as common


STAGES = ("root_types", "cuts", "cut_classes", "completions", "geometry")


def audit_root(rank, case):
    graph, daughters, order, root, pinned = case
    adj = source.explicit_adjacency(graph, daughters, 0)
    chosen = tuple(source.vertices(root & source.W))
    marked = root & source.MARKS
    old = adj[source.SIZE]
    assert old and not old & ~root
    assert all(not adj[v] & root for v in source.vertices(root))
    grade_w = sum(adj[x].bit_count() + pinned[x] for x in chosen)
    deficit = sum(7 - pinned[x] for x in chosen)
    outside = tuple(v for v in range(source.SIZE) if not root & (1 << v))
    crossings = tuple((adj[v] & root).bit_count() for v in outside)
    shortage = sum(max(0, 2 - q) for q in crossings)
    excess = sum(max(0, q - 2) for q in crossings)
    if rank == "xi4":
        extra = sum(daughters[v] for v in chosen) - 1
        assert (
            order == 11
            and len(chosen) == 4
            and marked.bit_count() == 1
            and grade_w == 40
        )
        assert excess == 0 and deficit + shortage == extra
        assert sum(crossings) == 12 + deficit - extra
    elif rank == "xi5":
        assert order == 11 and len(chosen) == 5 and not marked and grade_w in (49, 50)
        assert not deficit and not shortage and excess == grade_w - 49
        assert sum(daughters[v] for v in chosen) == 4
    elif rank == "xii6":
        assert (
            order == 12
            and len(chosen) == 4
            and marked.bit_count() == 2
            and grade_w == 40
        )
        assert not deficit and not shortage and not excess
        assert sum(daughters[v] for v in chosen) == 2
    else:
        assert (
            order == 12
            and len(chosen) == 5
            and marked.bit_count() == 2
            and grade_w >= 45
        )
        assert not deficit and not shortage and excess == grade_w - 45
        assert sum(daughters[v] for v in chosen) == 2


def replay(ranks, output, audit_every):
    with output.open("w", encoding="utf-8") as out:
        for rank in ranks:
            start = perf_counter()
            generated = Counter()
            counts = Counter()
            for index, case in enumerate(source.geometries(rank, generated)):
                audit_root(rank, case)
                check = index % audit_every == 0
                top = common.top(case, counts, check)
                if top is not None:
                    shape, caps, removed, maxima = top
                    if not check:
                        audit = Counter()
                        audited_top = common.top(case, audit, True)
                        assert audited_top is not None and audited_top[1:] == top[1:]
                        counts["independently audited upper geometries"] += 1
                        counts["positive audit rounds"] += audit["direct audit rounds"]
                        counts["positive audited centered options"] += audit[
                            "audited centered options"
                        ]
                        counts["positive audited maximum options"] += audit[
                            "audited maximum options"
                        ]
                    labels = common.exact(case, shape, caps, counts)
                    graph, daughters, root_order, root_support, pinned = case
                    record = {
                        "rank": rank,
                        "index": index,
                        "graph": graph,
                        "daughters": daughters,
                        "root order": root_order,
                        "root support": root_support,
                        "pinned lows": pinned,
                        "caps": caps,
                        "T deletions": removed,
                        "maxima": maxima,
                        "labels": labels,
                    }
                    print(json.dumps(record), file=out, flush=True)
                    if any(label["high joint"] for label in labels):
                        print(json.dumps(record), flush=True)
                    if counts["coverage SAT"]:
                        print(
                            json.dumps(
                                {
                                    "partial root counts": generated,
                                    "partial counts": counts,
                                }
                            ),
                            flush=True,
                        )
                        return False
                common.clear()
                if (index + 1) % 10000 == 0:
                    report = {
                        "rank": rank,
                        "checkpoint": index + 1,
                        "counts": counts,
                        "seconds": round(perf_counter() - start, 3),
                    }
                    print(json.dumps(report), file=out, flush=True)
                    print(json.dumps(report), flush=True)
            assert tuple(generated[k] for k in STAGES) == source.EXPECTED[rank][:5], (
                generated
            )
            report = {
                "rank": rank,
                "rooted census": generated,
                "counts": counts,
                "seconds": round(perf_counter() - start, 3),
            }
            print(json.dumps(report), file=out, flush=True)
            print(json.dumps(report), flush=True)
    return True


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--rank",
        action="append",
        choices=("xi4", "xi5", "xii6", "xii7w5"),
        required=True,
    )
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--audit-every", type=int, default=1000)
    args = parser.parse_args()
    assert args.audit_every > 0
    raise SystemExit(0 if replay(args.rank, args.output, args.audit_every) else 1)
