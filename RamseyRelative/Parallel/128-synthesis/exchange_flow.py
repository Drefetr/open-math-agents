"""Finite checks for ExchangeFlow.md. Run with assertions enabled."""
from networkx import DiGraph, maximum_flow_value
from cut_rewiring import conflicts, edge, safe, powers
from variable_copies import independent


def check(v, e, base, labels, blocks, requests, reverse=False, bare=False):
    choices = independent(v, e) if bare else safe(v, e)
    cap = max(map(len, choices))
    assert base in choices
    bad = conflicts(v, e)
    assert not bare or bad == e
    owner = {t: i for i, block in enumerate(blocks) for t in block}
    assert len(owner) == sum(map(len, blocks))
    entries = {y: i for i, label in enumerate(labels) for y in label}
    assert all(len({frozenset(z for z in v if edge(y, z) in e)
                    for y in label}) == 1 for label in labels)
    size = sum(requests)
    net = DiGraph()
    links = {t: set() for t in owner}
    for i, req in enumerate(requests):
        net.add_edge("source", ("i", i), capacity=req)
        for t in blocks[i]:
            net.add_edge(("i", i), ("t", t), capacity=1)
    net.add_node("sink")
    for y in v-base:
        dest = ("i", entries[y]) if y in entries else "sink"
        net.add_edge(("y", y), dest, capacity=1)
    lookup = set(choices)
    for s in choices:
        if any(s | {x} in lookup for x in v-s):
            continue
        present = {i for i, label in enumerate(labels) if label <= s}
        assert all(not labels[i] & s or i in present for i in range(len(labels)))
        if sum(requests[i] for i in present) <= cap-len(s):
            continue
        restored = set()
        for i in present:
            wanted = len(labels[i])+requests[i]
            omitted = sorted(blocks[i]-s, reverse=reverse)
            assert len(omitted) >= wanted
            restored.update(omitted[:wanted])
        for z in bad:
            if z <= s | restored:
                pick = max if reverse else min
                t, y = pick(z & restored), pick(z & (s-base))
                if owner[t] != entries.get(y):
                    links[t].add(y)
                    net.add_edge(("t", t), ("y", y), capacity=size+1)
    flow = maximum_flow_value(net, "source", "sink")
    best, total = size, 0
    for b in powers(range(len(labels))):
        all_points = set().union(*(blocks[i] for i in b))
        for kept in powers(all_points):
            paid = {y for t in kept for y in links[t] if entries.get(y) not in b}
            price = size-sum(requests[i] for i in b)+len(all_points-kept)+len(paid)
            best = min(best, price)
            weights = {x: int(x not in paid) for x in v}
            for i in b:
                for x in labels[i]:
                    weights[x] = 0
                weights[min(labels[i])] = max(0, len(labels[i])+requests[i]-len(blocks[i]-kept))
            assert sum(weights.values()) >= len(v)+size-price
            assert max(sum(weights[x] for x in s) for s in choices) <= cap
            total += 1
    assert flow == best
    return total, flow, links


def relay(r, missing):
    base = set(range(4*r))
    labels = [{4*r+i} for i in range(r)]+[set(range(5*r, 6*r))]
    blocks = [{2*i, 2*i+1} for i in range(r)]+[set(range(2*r, 4*r))]
    v = set(range(8*r-missing))
    e = {edge(x, t) for label, block in zip(labels, blocks) for x in label for t in block}
    e.update(edge(x, 2*i+1) for x in labels[-1] for i in range(r))
    e.update(edge(2*r+j, 6*r+j) for j in range(2*r-missing))
    count, flow, links = check(v, e, base, labels, blocks, [1]*r+[r], bare=True)
    assert flow == 2*r-missing
    assert all(links[2*i+1] == labels[-1] for i in range(r))
    return count


if __name__ == "__main__":
    counts = sum(relay(r, loss) for r in (1, 2) for loss in (0, 1))
    # Two triangle blockers, with their outside tips sharing contacts.
    for rev in (False, True):
        v = set(range(7))
        e = {edge(4, i) for i in range(4)} | {edge(0, 1), edge(2, 3),
             edge(0, 5), edge(1, 5), edge(2, 6), edge(3, 6)}
        counts += check(v, e, set(range(4)), [{4}], [set(range(4))], [1], rev)[0]
    # In the five-cycle the singleton request still routes after either terminal loss.
    _, flow, links = check(set(range(5)), {edge(i, (i+1)%5) for i in range(5)},
                           {0, 2}, [{1}], [{0, 2}], [1], bare=True)
    assert flow == 1 and links[0] == {4} and links[2] == {3}
    print("Normalized cuts, weighted projections and integral flows passed:", counts)
