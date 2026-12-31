"""Finite checks for ReverseStars.md. No large Ramsey instances."""
from itertools import combinations, product
from cut_rewiring import edge, powers, conflicts


def control(n, base):
    s = set(range(n))
    subsets = powers(s)
    ind = max((a for a in subsets if not any(e <= a for e in base)), key=len)
    graph = set(base)
    links = {i+n: set() for i in s-ind}
    for e in base:
        i, j = sorted(e, key=lambda v: (v in ind, v))
        links[n+i].add(e)
        graph.update((edge(n+i, i), edge(n+i, j)))
    o = set(links)
    bad = conflicts(s | o, graph)
    assert bad == {e | {x} for x in o for e in links[x]}
    assert all(links[x] and all(x-n in e for e in links[x]) for x in o)
    for a in subsets:
        allowed = {x for x in o if not any(e <= a for e in links[x])}
        assert len(a)+len(allowed) <= n
    for t in powers(o):
        kept = s-{x-n for x in t}
        assert not any(b <= kept | t for b in bad)
    return len(subsets)+2**len(o)


def assignment(links, quota, mode):
    used = set()
    starts = {}
    for x, edges in enumerate(links):
        available = [e for e in edges if not e & used]
        for group in combinations(available, quota):
            pts = set().union(*group)
            if mode == 'matching' and len(pts) == 2*quota:
                for e in group:
                    starts[min(e)] = x
            elif mode == 'star' and len(set.intersection(*map(set, group))) == 1:
                hub, = set.intersection(*map(set, group))
                for v in pts-{hub}:
                    starts[v] = x
            else:
                continue
            used.update(pts)
            break
    return starts


def second(starts, links):
    free = set(starts)
    owners = set(starts.values())
    records = []
    for y, edges in enumerate(links):
        if y in owners:
            continue
        for e in edges:
            if e <= free:
                records.append((y, e))
                free -= e
                break
    reserved = {y for y, _ in records}
    assert not any(e <= free for y, edges in enumerate(links)
                   if y not in owners | reserved for e in edges)
    assert len(free) == len(starts)-2*len(records)
    return len(records)


def budget(rows, n, k):
    # Abstract the uniform deletion test. Verify the greedy use of distinct tips.
    sets = powers(range(n))
    if any(len(set().union(*(rows[i] for i in a))) < k for a in sets if 2*len(a) >= n):
        return 0
    b = k//(2*n)
    live, used = set(range(n)), set()
    for _ in range(n//2):
        i = max(live, key=lambda j: len(rows[j]-used))
        taken = sorted(rows[i]-used)[:b]
        assert len(taken) == b
        used.update(taken)
        live.remove(i)
    assert len(used) == b*(n//2)
    return 1


def repeated(b):
    # Common star at zero, and one private edge for each tip after the first.
    leaves = {1, 2, 3}
    base = set(range(4+2*(b-1)))
    graph = {edge(0, i) for i in leaves}
    tips = set(range(len(base), len(base)+b))
    for j, x in enumerate(sorted(tips)):
        graph.update(edge(x, i) for i in leaves | {0})
        if j:
            u = 2*j+2
            graph.update((edge(u, u+1), edge(x, u), edge(x, u+1)))
    bad = conflicts(base | tips, graph)
    assert all(len(t & tips) == 1 and len(t & base) == 2 for t in bad)
    for a in powers(base):
        allowed = {x for x in tips if not any(e <= a | {x} for e in bad)}
        assert len(a)+len(allowed) <= len(base)
    for veto in powers(base-{0}):
        used = set(veto) | {0}
        m = 0
        for x in tips:
            choice = next((e-{x} for e in bad if x in e and not e & used), None)
            if choice:
                used.update(choice)
                m += 1
        assert 3*m >= b-1-len(veto)


if __name__ == '__main__':
    repeated(5)
    count = sum(control(n, {edge(i, (i+1) % n) for i in range(n)}) for n in (5, 7, 9))
    count += control(8, {edge(i, j) for i in range(4) for j in range(4, 8)})
    for mode in ('matching', 'star'):
        links = [[edge(j+i, j+4+i if mode == 'matching' else j+4)
                  for i in range(4)] for j in (0, 8)]
        links.extend([[edge(i, i+8)] for i in range(4)])
        starts = assignment(links, 4, mode)
        assert len(starts) == 8 and second(starts, links) == 4
    pool = set(range(22))
    choices = [pool-set(range(i, i+8)) for i in (0, 4, 8, 10)]
    passed = sum(budget(rows, 4, 16) for rows in product(choices, repeat=4))
    assert passed
    print("Control traces:", count, "both assignments passed, budget systems:", passed)
