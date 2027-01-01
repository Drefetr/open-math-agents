"""Small regression tests for DeepPacket, standard library only."""
from random import Random
from record_splits import conflicts, e, subsets, pairs, safe, rank

rng = Random(151)


def cover(v, lists):
    return next(z for z in subsets(v) if all(z & edge for edge in lists))


def ownership():
    actions = [0, 0]
    for _ in range(180):
        v = set(range(7))
        names = set(range(7, 11))
        edges = set()
        for a in pairs(v | names):
            if a <= names or rng.random() > .38:
                continue
            i, j = a
            common = {z for z in (v | names)-a if e(z, i) in edges and e(z, j) in edges}
            if not any(b <= common for b in edges):
                edges.add(a)
        f = conflicts(v | names, edges)
        blocks = {i: [a-{i} for a in f if i in a] for i in names}
        z = {rng.randrange(7)}
        used = set(z)
        failed, success = [], []
        budget = {i: rng.randint(1, 2) for i in names}
        for i in sorted(names):
            count = 0
            for a in blocks[i]:
                if count < budget[i] and not a & used:
                    used.update(a)
                    count += 1
            (success if count == budget[i] else failed).append(i)
        if len(failed) >= 2:
            assert all(a & used for i in failed for a in blocks[i])
            assert len(used) < len(z) + 2*sum(budget.values())
            actions[0] += 1
        else:
            actions[1] += 1
            for t in subsets(success):
                if len(t) < 3:
                    continue
                cost = 0
                for u in subsets(t):
                    if len(u) == 3:
                        row = {x for x in v-z if any(e(x, i) in edges for i in u)}
                        cost += len(cover(row, [a for a in f if a <= row]))
                assert cost >= sum(budget[i] for i in t)-rank(v | names, f)
        q = rng.randint(0, 2)
        cap = max(len(s)+q*len(s & names) for s in subsets(v | names) if safe(s, f))
        b = set(rng.sample(sorted(names), 2))
        hit = cover(v, [a for i in b for a in blocks[i]])
        fibres = {x: [(x, j) for j in range(1+q*(x in names))]
                  for x in (v | names)-b-hit}
        out = {e(a, c) for i, j in edges for a in fibres.get(i, [])
               for c in fibres.get(j, [])}
        vertices = set().union(*fibres.values())
        assert rank(vertices, conflicts(vertices, out)) <= cap-(1+q)*len(b)
    assert all(actions)
    print("Greedy cover / simultaneous assignment and depth checks", actions)


def layers():
    # Greedy maximum independent layers in triangle-free controls.
    checked = 0
    for _ in range(70):
        v = set(range(15))
        edges = set()
        for a in pairs(v):
            i, j = a
            if rng.random() < .36 and not any(
                    e(i, x) in edges and e(j, x) in edges for x in v-a):
                edges.add(a)
        remaining, classes = v.copy(), []
        while remaining:
            independent = max((s for s in subsets(remaining) if safe(s, edges)), key=len)
            for earlier in classes:
                for t in subsets(independent):
                    assert len({y for y in earlier if any(e(y, x) in edges for x in t)}) >= len(t)
            classes.append(independent)
            remaining -= independent
        deleted = {x for x in v if rng.random() < .22}
        for i, j in pairs(range(len(classes))):
            a, b = classes[i], classes[j]
            if len((a | b) & deleted) < min(len(a), len(b)):
                assert any(e(x, y) in edges for x in a-deleted for y in b-deleted)
                checked += 1
    print("Surviving mixed-class conflicts", checked)


def opening():
    # One C5, two classes, the private edges and dummy label.
    f = set(range(5))
    labels = {5, 6, 7, 8}
    x, y = 5, 6
    groups = {x: {0, 2}, y: set(), 7: {1, 3}, 8: {4}}
    edges = {e(i, (i+1) % 5) for i in f}
    edges.update(e(i, a) for i in labels for a in groups[i])
    v = f | labels
    deleted = {x, y} | groups[x]
    for i in sorted(labels):
        for _ in range(2):
            z, w = len(v), len(v)+1
            v.update((z, w))
            edges.update((e(z, w), e(i, w)))
            edges.update(e(z, j) for j in labels-{i})
            deleted.add(z)
            if i == x:
                deleted.add(w)
    assert conflicts(v, edges) == edges
    cap = 2+2*len(labels)+1
    assert rank(v, edges) == cap
    for s in subsets(v-deleted):
        if safe(s, edges):
            assert safe(s | {x}, edges)
            assert len(s)+len(s & labels) <= cap-1
    print("Private-edge opening and conditional cap passed")


if __name__ == "__main__":
    ownership()
    layers()
    opening()
