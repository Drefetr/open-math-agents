"""Labeled verification of the six five-P leaf placements at g=2."""

from collections import Counter
from itertools import combinations


P = tuple(range(5))
U = tuple(range(7, 14))
H = frozenset(range(14))
CASES = {
    'outside-and-isolated': (7, None),
    'same-outside': (7, 7),
    'distinct-outside': (7, 8),
    'p-and-isolated': (0, None),
    'p-and-outside': (0, 7),
    'distinct-p': (0, 1),
}


def base_graphs():
    pairs = list(combinations(P, 2))
    for mask in range(1 << len(pairs)):
        adj = [set() for _ in P]
        for k, (u, v) in enumerate(pairs):
            if mask & 1 << k:
                adj[u].add(v)
                adj[v].add(u)
        if any(adj[u] & adj[v] for u, v in pairs if v in adj[u]):
            continue
        yield adj


def run_case(parent):
    stats = Counter(p_graphs=0, cross_cuts=0, star_cuts=0, completions=0, passes=0)
    leaves = tuple(parent.count(i) for i in range(14))
    K = sum(leaves[p] for p in P)

    def passes_stars(adj, possible):
        if any(len(adj[u]) > 9 for u in U):
            return False
        cmax = [5]*5 + [7,7] + [min(6,9-len(adj[u])) for u in U]
        for p in P:
            selected = adj[p]
            omission = H - selected - {p}
            allowance = sum(cmax[u]-5 for u in selected)
            shortage = sum(max(0,2-len(possible[u]&selected)) for u in omission)
            if shortage > allowance:
                return False
        return True

    def check_columns(base, masks):
        stats['cross_cuts'] += 1
        adj = [set(x) for x in base] + [set() for _ in range(9)]
        for z, center in zip((5,6),parent):
            if center is not None:
                adj[z].add(center)
                adj[center].add(z)
        for u, neighbors in zip(U,masks):
            adj[u].update(neighbors)
            for p in neighbors:
                adj[p].add(u)
        possible = [set(x) for x in adj]
        optional = []
        for u,v in combinations(U,2):
            if adj[u].isdisjoint(adj[v]):
                possible[u].add(v)
                possible[v].add(u)
                optional.append((u,v))
        if not passes_stars(adj,possible):
            return
        stats['star_cuts'] += 1

        def interiors(i):
            if i == len(optional):
                stats['completions'] += 1
                stats['passes'] += int(passes_stars(adj,adj))
                return
            interiors(i+1)
            u,v = optional[i]
            if not (adj[u]&adj[v]) and len(adj[u]) < 9 and len(adj[v]) < 9:
                adj[u].add(v)
                adj[v].add(u)
                interiors(i+1)
                adj[u].remove(v)
                adj[v].remove(u)

        interiors(0)

    for base in base_graphs():
        d = [len(row) for row in base]
        if any(not (1+leaves[p] <= d[p] <= 5-leaves[p]) for p in P):
            continue
        target_bonus = 20 - 4*K - sum(leaves[p]*d[p] for p in P)
        suffix_bound = [sum(4 if leaves[u] else 3 for u in U[j:]) for j in range(8)]
        if suffix_bound[0] < target_bonus:
            continue
        stats['p_graphs'] += 1
        need = [5-d[p]-leaves[p] for p in P]
        sub = [frozenset(group) for count in range(6) for group in combinations(P,count)
               if all(v not in base[u] for u,v in combinations(group,2))]

        def cross(cur, start, bonus):
            j = len(cur)
            remaining = 7-j
            if max(need) > remaining or bonus+suffix_bound[j] < target_bonus:
                return
            if remaining == 0:
                check_columns(base,cur)
                return
            if j and leaves[U[j]] != leaves[U[j-1]]:
                start = 0
            mandatory = {p for p in P if need[p] == remaining}
            available = {p for p in P if need[p] > 0}
            for i in range(start,len(sub)):
                mask = sub[i]
                if not mandatory <= mask <= available:
                    continue
                maximum_c = min(6,9-len(mask)-leaves[U[j]])
                additional = (maximum_c-5+leaves[U[j]])*len(mask)
                for p in mask:
                    need[p]-=1
                cross(cur+[mask],i,bonus+additional)
                for p in mask:
                    need[p]+=1

        cross([],0,0)
    return stats


if __name__ == '__main__':
    for name, parent in CASES.items():
        print(name, dict(run_case(parent)), flush=True)
