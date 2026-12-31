"""Finite controls for ShortRequests.md. The small K tests are combinatorial."""
from cut_rewiring import powers


def levels():
    # A tree where each surviving internal point has two children.
    # Include requests of different sizes so their lookback windows differ.
    k = 4
    requests = [{v, (v-1)//2} for v in range(1, 31)]
    requests.extend([{2, 8, 18}, {3, 5, 10, 21}])
    layers = [set(range(31))]
    labels = {}
    while layers[-1]:
        j = len(layers)-1
        alive = set()
        for w in layers[-1]:
            for r in range(1, k+1):
                old = layers[max(0, j+1-k//r)]
                if sum(w in s and len(s) == r and s <= old for s in requests) > 1:
                    alive.add(w)
                    break
            else:
                labels[w] = j
        layers.append(alive)
        assert len(layers) <= 4*k+2
    assert max(labels.values()) >= 4
    for w in labels:
        for r in range(1, k+1):
            candidates = [s for s in requests if w in s and len(s) == r]
            light = [s for s in candidates if min(labels[v] for v in s)
                     >= labels[w]+1-k//r]
            assert len(light) <= 1
            for s in candidates:
                if s not in light:
                    assert labels[w]-min(labels[v] for v in s) >= k//r


def replay(requests, labels, root):
    # Singleton blockers give a prescribed minimal request per site.
    k = 4
    sites = set(range(len(requests)))
    assert len(set.union(*requests)) == len(sites)
    for sub in powers(sites):
        if sub and len(sub) < len(sites):
            assert len(set.union(*(requests[v] for v in sub))) >= len(sub)+1
    pending = sites.copy()
    paid, roles, pointer, order = {}, {}, {}, []
    followers = {}
    light = {}
    for v, req in enumerate(requests):
        light[v] = {w for w in req if min(labels[u] for u in req)
                    >= labels[w]+1-k//len(req)} if len(req) <= k else set()

    def visit(v, role, w=None):
        if w is not None:
            pointer[v] = paid[w]
        roles[v] = role
        pending.remove(v)
        order.append(v)
        new = sorted(requests[v]-paid.keys())
        for i, u in enumerate(new):
            paid[u] = (v, i)

    visit(root, "root")
    while pending:
        priority = {v for v in pending if light[v] & paid.keys() or
                    (len(requests[v]) > k and requests[v] & paid.keys())}
        if priority:
            v = min(priority)
            ready = light[v] & paid.keys()
            visit(v, "ready" if ready else "long", min(ready or requests[v] & paid.keys()))
            continue
        v = min(v for v in pending if requests[v] & paid.keys())
        before = set(paid)
        visit(v, "start", min(requests[v] & paid.keys()))
        while True:
            w = min(requests[v], key=lambda x: (labels[x], x))
            assert paid[w][0] == v
            u = min(u for u in pending if w in requests[u])
            if light[u] & paid.keys():
                break
            followers[v] = u
            if len(requests[u]) > k:
                visit(u, "end", w)
                assert requests[u].isdisjoint(before) and len(paid)-len(before) > k
                break
            assert min(labels[x] for x in requests[u]) <= labels[w]-k//len(requests[u])
            visit(u, "follow", w)
            v = u

    # Recover order from roles and pointer addresses alone.
    seen, trace = {}, []
    remaining = sites.copy()
    while remaining:
        if not trace:
            v = root
        elif trace[-1] in followers:
            v, = [i for i in remaining if roles[i] in ("end", "follow")
                  and pointer[i][0] == trace[-1]]
        else:
            eligible = {i for i in remaining if pointer[i] in seen}
            v = min({i for i in eligible if roles[i] in ("ready", "long")}
                    or {i for i in eligible if roles[i] == "start"})
        if v != root:
            point = seen[pointer[v]]
            assert point in requests[v]
            if roles[v] == "ready":
                assert point in light[v]
        remaining.remove(v)
        trace.append(v)
        for i, w in enumerate(sorted(requests[v]-set(seen.values()))):
            seen[v, i] = w
    assert trace == order
    return set(roles.values())


if __name__ == "__main__":
    levels()
    cycle = [{v, (v+1) % 9} for v in range(9)]
    heights = [6, 6, 4, 2, 0, 0, 0, 0, 0]
    assert {"follow", "ready", "start"} <= replay(cycle, heights, 0)
    cycle[2] = set(range(2, 7))
    assert "end" in replay(cycle, heights, 0)
    assert "long" in replay(cycle, heights, 3)
    for root in range(9):
        replay(cycle, heights, root)
    print("Level windows, strict drops, long endpoints and one-pointer replay passed.")
