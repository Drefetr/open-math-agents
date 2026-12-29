"""Standalone signed-host replay. No row-search, SAT or witness-library imports."""
import argparse
import json
from itertools import combinations, product


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def read_json(path):
    def unique(items):
        obj = dict(items)
        require(len(obj) == len(items), "duplicate field")
        return obj
    with open(path, encoding="utf-8") as stream:
        return json.load(stream, object_pairs_hook=unique)


def pair(x, y):
    return (x, y) if x < y else (y, x)


def points(edges):
    return {x for e in edges for x in e}


def budget(limit):
    require(limit is None or (type(limit) is int and limit >= 0), "bad limit")

    def spend():
        nonlocal limit
        if limit is not None:
            if not limit:
                raise TimeoutError("host search cutoff")
            limit -= 1
    return spend


def geometry(edges):
    """Classify all ambient edges once. Triangle records are triples of edges."""
    adj = {x: set() for x in points(edges)}
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    triangles, bare = [], set()
    for u, v in sorted(edges):
        common = adj[u] & adj[v]
        if not common:
            bare.add((u, v))
        for w in sorted(common):
            require(not (adj[w] & common), "K4")
            if v < w:
                triangles.append(((u, v), (u, w), (v, w)))
    return bare, triangles


def safe_excess(n, cap, bare, triangles, spend):
    """Is there a safe (cap + 1)-set? Branch on points included in order."""
    forbidden = [0] * n
    for x, y in bare:
        forbidden[x] |= 1 << y
    links = [[] for _ in range(n)]
    for (x, y), (_, z), _ in triangles:
        links[y].append((1 << x, 1 << z))

    def choose(pool, picked, need):
        spend()
        if need == 0:
            return True
        while pool.bit_count() >= need:
            bit = pool & -pool
            pool ^= bit
            i = bit.bit_length() - 1
            blocked = forbidden[i]
            for low, high in links[i]:
                if picked & low:
                    blocked |= high
            if choose(pool & ~blocked, picked | bit, need - 1):
                return True
        return False

    return choose((1 << n) - 1, 0, cap + 1)


def pattern31(colours):
    """Check for the two signed pentagons, ignoring unused labels."""
    adj = {v: [] for v in points(colours)}
    for x, y in colours:
        adj[x].append(y)
        adj[y].append(x)
    if sorted(map(len, adj.values())) != [2] * 8 + [4]:
        return False
    hub = next(v for v in adj if len(adj[v]) == 4)
    unseen = set(colours)
    words = []
    while any(pair(hub, v) in unseen for v in adj[hub]):
        x = hub
        word = ""
        while True:
            edge = next((pair(x, y) for y in sorted(adj[x])
                         if pair(x, y) in unseen), None)
            if edge is None:
                return False
            unseen.remove(edge)
            word += str(colours[edge])
            x = edge[0] if edge[1] == x else edge[1]
            if x == hub:
                break
        words.append(word)
    return not unseen and sorted(words) == ["01010", "10101"]


def link_report(root, marked, sign, spend):
    domain = points(e for e in marked if root in e) - {root}
    clauses = {e: s for e, s in sign.items() if set(e) <= domain}
    require(len(clauses) == 10 and sum(clauses.values()) == 5, "full clause counts")
    labels = sorted(points(clauses))
    # A point used with only one sign can always satisfy all incident
    # clauses at once. None of them could be individually necessary.
    for x in labels:
        require({s for e, s in clauses.items() if x in e} == {0, 1},
                "one-sign spoke")
    removed = {}
    for values in product((0, 1), repeat=len(labels)):
        spend()
        a = dict(zip(labels, values))
        failures = [(x, y) for (x, y), s in clauses.items() if a[x] == a[y] == s]
        require(failures, "satisfiable full link")
        if len(failures) == 1:
            removed.setdefault(failures[0], [v for v in labels if a[v]])
    require(len(removed) == 10, "redundant clause")
    return {"root": root, "pattern31": pattern31(clauses),
            "isolates": sorted(domain - set(labels)),
            "release": [[u, v, removed[u, v]] for u, v in sorted(clauses)]}


def colourable(triangles, spend):
    """Solve edge NAE by exhaustive branching and unit propagation."""
    def search(assignment):
        spend()
        while True:
            changed = False
            branch = None
            for tri in triangles:
                signs = {assignment[e] for e in tri if e in assignment}
                if len(signs) == 2:
                    continue
                free = [e for e in tri if e not in assignment]
                if not free:
                    return False
                if len(free) == 1:
                    assignment[free[0]] = 1 - next(iter(signs))
                    changed = True
                elif branch is None:
                    branch = free[0]
            if not changed:
                break
        if branch is None:
            return True
        return any(search({**assignment, branch: s}) for s in (0, 1))
    return search({})


def components(triangles):
    """Connected components of the constraints via shared edge variables."""
    at = {}
    for t in triangles:
        for e in t:
            at.setdefault(e, []).append(t)
    todo = set(triangles)
    for t in triangles:
        if t not in todo:
            continue
        todo.remove(t)
        stack = [t]
        group = []
        while stack:
            u = stack.pop()
            group.append(u)
            for e in u:
                for v in at[e]:
                    if v in todo:
                        todo.remove(v)
                        stack.append(v)
        yield group


def live_vertices(triangles, spend):
    """Union of supports of all edge-minimal noncolourable subgraphs."""
    live = set()
    for group in components(triangles):
        visited = set()

        def bad(edges):
            return not colourable([t for t in group if all(e in edges for e in t)],
                                  spend)

        def visit(edges):
            spend()
            if edges in visited or points(edges) <= live:
                return
            visited.add(edges)
            if not bad(edges):
                return
            core = edges
            for e in sorted(edges):
                if bad(core - {e}):
                    core = core - {e}
            live.update(points(core))
            if points(edges) <= live:
                return
            for e in sorted(core):
                visit(edges - {e})

        visit(frozenset(e for t in group for e in t))
    return live


def route(n, marked, bare, triangles, roots, trials, spend):
    """Replay actual choices. Only vertices in roots are removed."""
    remaining = set(range(n))
    history = []
    for step, (root, trial) in enumerate(zip(roots, trials, strict=True)):
        live = live_vertices(triangles, spend)
        require(live, "colourable before deletion")
        require(trial in live and root in live, "nonlive choice")

        def degree(x, graph, pool):
            return sum(pair(x, y) in graph for y in pool if x != y)

        m = {v: degree(v, marked, live) for v in live}
        b = {v: degree(v, bare, remaining) for v in live}
        pay = {v: 2 * m[v] + 4 * b[v] for v in live}
        score = {v: 3 * m[v] + 2 * b[v] for v in live}
        require(pay[trial] == max(pay.values()), "trial not maximal")

        def erase(x):
            return [t for t in triangles if all(x not in e for e in t)]

        first = colourable(erase(trial), spend)
        if first:
            require(root == trial, "ignored successful trial")
        else:
            require(score[root] == max(score.values()), "adaptive choice not maximal")
        triangles = erase(root)
        remaining.remove(root)
        stop = first or colourable(triangles, spend)
        require(stop == (step == len(roots) - 1), "wrong stopping time")
        history.append({"live": sorted(live), "trial": trial, "first": first,
                        "deleted": root, "stop": stop, "pay": pay[root],
                        "energy": sum(m.values()) - 8 * len(live),
                        "degrees": [[v, m[v], b[v]] for v in sorted(live)]})
    return history


def validate(data, limit=None):
    try:
        return _validate(data, budget(limit))
    except RecursionError as exc:
        raise TimeoutError("host recursion depth") from exc


def _validate(data, spend):
    keys = {"n", "cap", "edges", "one", "roots"}
    require(type(data) is dict and set(data) in (keys, keys | {"walk"}), "host schema")
    n, cap, roots = data["n"], data["cap"], data["roots"]
    require(type(n) is int and n >= 0 and type(cap) is int and cap >= 4, "n or cap")

    def label(v):
        return type(v) is int and 0 <= v < n

    def read_edges(key):
        edges = set()
        require(type(data[key]) is list, "edge list")
        for e in data[key]:
            require(type(e) is list and len(e) == 2 and all(map(label, e))
                    and e[0] < e[1] and tuple(e) not in edges, "edge")
            edges.add(tuple(e))
        return edges

    require(type(roots) is list and len(roots) in (0, 3) and all(map(label, roots)),
            "roots")
    N = n - len(roots)
    require(sorted(roots) == list(range(N, n)), "terminal labels")
    edges, one = read_edges("edges"), read_edges("one")
    require(not any(u >= N for u, _ in edges), "adjacent roots")
    bare, triangles = geometry(edges)
    marked = edges - bare
    require(one <= marked and all(v < N for _, v in one), "invalid sign-1 edge")
    sign = {e: int(e in one) for e in sorted(marked) if e[1] < N}
    for tri in triangles:
        if all(e in sign for e in tri):
            require(len({sign[e] for e in tri}) == 2, "monochromatic triangle")
    links = [link_report(r, marked, sign, spend) for r in roots]
    record = {"status": "control", "links": links,
              "marked": len(marked), "bare": len(bare), "triangles": len(triangles)}
    require(not safe_excess(n, cap, bare, triangles, spend), "ambient cap exceeded")
    if "walk" in data:
        trials = data["walk"]
        require(roots and type(trials) is list and len(trials) == 3
                and all(map(label, trials)), "walk")
        record["walk"] = route(n, marked, bare, triangles, roots, trials, spend)
        record["status"] = "genuine"
    record["sides"] = [{"n": N, "cap": cap, "edges": [
        [u, v] for u, v in sorted(edges) if v < N and
        ((u, v) in bare or sign[u, v] == s)]} for s in (0, 1)]
    return record


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("host")
    parser.add_argument("--limit", type=int)
    args = parser.parse_args()
    try:
        print(json.dumps(validate(read_json(args.host), args.limit), sort_keys=True))
    except TimeoutError as exc:
        parser.exit(2, f"UNKNOWN {exc}\n")
    except ValueError as exc:
        parser.exit(1, f"invalid host {exc}\n")
