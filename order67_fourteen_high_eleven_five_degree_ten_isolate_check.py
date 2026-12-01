"""Independent set-based cut enumeration for one isolated eight-spoke high."""

from collections import Counter
from itertools import combinations, permutations, product
import json
import sys


F = frozenset(range(6 if '--six-grade-ten' in sys.argv else 5))
X = frozenset(range(13 - len(F)))
PAIRS = tuple(combinations(sorted(F), 2))


def f_graphs(d):
    permutations_with_types = [a+b for a,b in product(permutations(range(d)),permutations(range(d,len(F))))]
    seen = set()
    for edge_bits in range(1 << len(PAIRS)):
        edges = frozenset(edge for i,edge in enumerate(PAIRS) if edge_bits & 1 << i)
        if edges in seen or any({(i,j),(i,k),(j,k)} <= edges for i,j,k in combinations(sorted(F),3)):
            continue
        for iso in permutations_with_types:
            seen.add(frozenset(tuple(sorted((iso[i],iso[j]))) for i,j in edges))
        yield tuple(frozenset(v for v in F if tuple(sorted((u,v))) in edges) for u in sorted(F))


def independent(adj, s):
    return all(not adj[i] & s for i in s)


def modes(adj, u, p):
    for k in (2,3):
        for group in combinations(sorted(F-{u}), k):
            selected = frozenset(group)
            if not adj[u] <= selected or not independent(adj, selected):
                continue
            if k == 2 and selected&p or k == 3 and (len(adj[u])<2 or len(selected&p)>2):
                continue
            outside = {w: len(adj[w]&selected) for w in F-selected-{u}}
            if max(outside.values(),default=0) <= 2:
                yield (k==2,selected,outside)


def columns(adj, d, mode):
    d_set = frozenset(range(d))
    p_set = F-d_set
    allowed = []
    for n in range(len(F)+1):
        for group in combinations(sorted(F),n):
            column = frozenset(group)
            if not independent(adj,column):
                continue
            if any(not any(not chosen&column and n<= (2 if omit else 4-len(chosen&p_set))
                           and not any(v in column and deg==2 for v,deg in outside.items())
                           for omit,chosen,outside in mode[u]) for u in column&d_set):
                continue
            allowed.append(column)

    count = list(map(len,adj))

    def assign(out,start):
        if len(out)==len(X):
            yield tuple(out),list(count)
            return
        for j,column in enumerate(allowed[start:],start):
            nxt = [height+(u in column) for u,height in enumerate(count)]
            left = len(X)-1-len(out)
            if not all(nxt[u]<=4<=nxt[u]+left if u in d_set else nxt[u]<=10 and nxt[u]+left>=5 for u in F):
                continue
            before = list(count)
            count[:] = nxt
            yield from assign(out+[column],j)
            count[:] = before

    yield from assign([],0)


def passes(adj, cut, d, heights, u, mode, actual_x=None):
    omit, selected_f, crossings = mode
    old = frozenset(i for i,k in enumerate(cut) if u in k)
    pool = tuple(i for i in X-old if not cut[i]&selected_f)
    picks = (4 if omit else 2)-len(old)
    if picks<0 or any(cut[i]&selected_f for i in old):
        return False
    fixed_deficit = sum(2 if v<d else heights[v]-2 for v in selected_f)
    for extra in combinations(pool,picks):
        chosen = old|set(extra)
        unselected = X-chosen
        f_count = tuple(deg+sum(v in cut[i] for i in chosen) for v,deg in crossings.items())
        if any(n>2 or omit and n!=2 for n in f_count):
            continue
        gaps = {j:2-len(cut[j]&selected_f) for j in unselected}
        if min(gaps.values(),default=0)<0:
            continue
        if actual_x is not None:
            if not independent(actual_x, chosen) or any(len(cut[i])+len(actual_x[i])!=2 for i in chosen):
                continue
            if all(len(actual_x[j]&chosen)==n for j,n in gaps.items()):
                return True
            continue
        selection = sorted(chosen)
        initial_short = sum(2-n for n in f_count)+sum(gaps.values())
        initial_deficit = fixed_deficit+sum(len(cut[i])-1 for i in chosen)
        if omit and sum(2-len(cut[i]) for i in chosen)!=sum(gaps.values()):
            continue
        if not omit and initial_short+initial_deficit>10:
            continue

        def fill(i, deficit):
            if i==len(selection):
                shortage = sum(2-n for n in f_count)+sum(gaps.values())
                return shortage==0 if omit else deficit+shortage<=10
            v = selection[i]
            base = len(cut[v])
            if omit and base>2:
                return False
            available = tuple(j for j in unselected if gaps[j] and not cut[j]&cut[v])
            minimum = max(0,2-base)
            maximum = minimum if omit else min(len(available),4-base)
            for n in range(minimum,maximum+1):
                for use in combinations(available,n):
                    for j in use:
                        gaps[j]-=1
                    ok = fill(i+1,deficit+n)
                    for j in use:
                        gaps[j]+=1
                    if ok:
                        return True
            return False

        if fill(0,initial_deficit):
            return True
    return False


def check_c5(adj,cut,heights,mode):
    assert tuple(map(len,adj))==(2,)*5 and all(len(c)<=2 for c in cut)
    assert not any(not omit for entries in mode for omit,_,_ in entries)
    interior = tuple(combinations([i for i in X if len(cut[i])<2],2))
    completed = 0
    for mask in range(1<<len(interior)):
        edges = [edge for i,edge in enumerate(interior) if mask&1<<i]
        if any(cut[u]&cut[v] for u,v in edges):
            continue
        actual = [set() for _ in X]
        for u,v in edges:
            actual[u].add(v)
            actual[v].add(u)
        if any(len(cut[u])+len(actual[u])!=2 for u in X if cut[u]):
            continue
        if any(actual[u]&actual[v] for u,v in edges):
            continue
        if all(any(passes(adj,cut,5,heights,u,m,actual) for m in mode[u]) for u in range(5)):
            completed+=1
    return completed


def run(d):
    counts = Counter(graphs=0,withModes=0,cuts=0,cutPass=0,completed=0)
    p = frozenset(range(d,len(F)))
    for adj in f_graphs(d):
        counts['graphs']+=1
        all_modes = tuple(tuple(modes(adj,u,p)) for u in range(d))
        if any(not m for m in all_modes):
            continue
        counts['withModes']+=1
        for cut,height in columns(adj,d,all_modes):
            counts['cuts']+=1
            if all(any(passes(adj,cut,d,height,u,m) for m in all_modes[u]) for u in range(d)):
                counts['cutPass']+=1
                if len(F) == 5:
                    assert d == 5
                    counts['completed'] += check_c5(adj, cut, height, all_modes)
                else:
                    assert d == 2 and all(height[v] == 5 for v in p)
                    assert sum(p <= column for column in cut) == 3
    return counts


if __name__ == '__main__':
    expected = (
        (35, 0, 0, 0, 0), (57, 2, 0, 0, 0), (57, 8, 0, 0, 0),
        (35, 15, 94, 0, 0), (14, 12, 337, 6, 0),
    ) if len(F) == 5 else (
        (111, 0, 0, 0, 0), (231, 23, 1257, 11, 0), (271, 44, 44, 0, 0),
        (231, 86, 102, 0, 0), (111, 48, 81, 0, 0), (38, 28, 414, 0, 0),
    )
    for d in range(1, len(F)+1):
        counts = run(d)
        print(json.dumps({'d': d, **counts}), flush=True)
        recorded = tuple(counts[key] for key in ("graphs", "withModes", "cuts", "cutPass", "completed"))
        assert recorded == expected[d - 1]
