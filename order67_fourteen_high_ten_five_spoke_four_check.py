"""Labeled verification of four P and two seven-spoke highs."""

from collections import Counter
from itertools import combinations


P = tuple(range(4))
Z = (4, 5)
U = tuple(range(6, 14))
H = frozenset(range(14))
CASES = {
    'outside-and-isolated': (6, None),
    'same-outside': (6, 6),
    'distinct-outside': (6, 7),
    'p-and-isolated': (0, None),
    'p-and-outside': (0, 6),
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
    stats = Counter(p_graphs=0, cross_cuts=0, star_cuts=0, completions=0, upper_passes=0,
                    grades=0, growth_passes=0, final_passes=0)
    leaves = tuple(parent.count(i) for i in range(14))
    K = sum(leaves[p] for p in P)

    def passes_stars(adj, possible):
        if any(len(adj[u]) > 9 for u in U):
            return False
        cmax = [5]*4 + [7,7] + [min(6,9-len(adj[u])) for u in U]
        bmax = [10]*4 + [7+len(adj[z]) for z in Z] + [min(9,6+len(possible[u])) for u in U]
        for p in P:
            selected = adj[p]
            omission = H - selected - {p}
            allowance = sum(cmax[u]-5 for u in selected)
            shortage = sum(max(0,2-len(possible[u]&selected)) for u in omission)
            high_excess = sum(max(0,len(adj[u]&selected)-2) for u in omission)
            if shortage > allowance or sum(bmax[u] for u in selected)-high_excess < 46:
                return False
        return True

    def type_checks(adj):
        h = tuple(len(row) for row in adj)
        upper = [10]*4+[7+h[z] for z in Z]+[min(9,6+h[u]) for u in U]
        b = list(upper)
        c = [grade-degree for grade,degree in zip(b,h)]

        def fits(mark, support, n, r, center, cost=None):
            excess = center + sum(max(0,len(adj[u]&support)-2) for u in H-support-{mark})
            if n==8:
                return excess+sum(cost[u] for u in support)<=2
            floor = 52 if n==9 else 63
            bare = 5*(n-len(support))+sum(b[u] for u in support)
            deficit = sum(7-c[u] for u in support)+sum(max(0,2-len(adj[u]&support)) for u in H-support-{mark})
            return bare-excess>=floor and deficit<=5*n+28-r-floor and (
                cost is None or excess+sum(cost[u] for u in support)<=(19 if n==9 else 36)
            )

        def stars(cost=None):
            return all(fits(p,adj[p],10,5,8,cost) for p in P)

        def grows(mark,cost):
            memo=set()
            def check(n,support,r):
                state=(n,support,r)
                if state in memo: return False
                memo.add(state)
                center=max(0,r+len(adj[mark]&support)-2,2*b[mark]-n-2)
                if n>=8 and fits(mark,support,n,r,center,cost):
                    return True
                if n==10: return False
                high_options=H-support-{mark}
                kinds=[(support,r,1)]
                if n>len(support): kinds.append((support,max(0,r-1),2))
                kinds.extend((support-{u},r,2) for u in support)
                for kept,r1,maximum in kinds:
                    options=[u for u in high_options if adj[u].isdisjoint(kept)]
                    for count in range(maximum+1):
                        for additions in combinations(options,count):
                            if any(v in adj[u] for u,v in combinations(additions,2)):
                                continue
                            if check(n+1,kept|frozenset(additions),r1):
                                return True
                return False
            return check(b[mark],frozenset(adj[mark]),c[mark])

        def marked_leaf_fails(mark):
            if b[mark]!=8 or c[mark]!=7:
                return False
            parent_vertex, = adj[mark]
            if b[parent_vertex] not in (9,10):
                return False
            pool = H - adj[parent_vertex] - {parent_vertex}
            for additions in combinations(sorted(pool),3):
                if any(v in adj[u] for u,v in combinations(additions,2)):
                    continue
                if fits(mark,frozenset(additions)|{parent_vertex},10,5,4):
                    return False
            return True

        def assign(index):
            if not stars(): return
            if index==14:
                stats['grades']+=1
                cost=[4 if i in P else 5 if (b[i],c[i])==(9,6) else 2 if b[i]==9 else 3 if b[i]==8 and h[i]<=2 else 0
                      for i in range(14)]
                if not stars(cost) or any(not grows(i,cost) for i in (*Z,*U)):
                    return
                stats['growth_passes']+=1
                all_low_good=all(
                    (b[i],c[i]) in {(10,5),(9,6),(8,7)} or ((b[i],c[i])==(9,5) and len(adj[i]&set(P))<4)
                    for i in H
                )
                if not all_low_good or not any(marked_leaf_fails(z) for z in Z):
                    stats['final_passes']+=1
                return
            for value in range(upper[index],max(6,h[index])-1,-1):
                b[index]=value
                c[index]=value-h[index]
                assign(index+1)
            b[index]=upper[index]
            c[index]=upper[index]-h[index]

        assign(U[0])

    def check_columns(base, masks):
        stats['cross_cuts'] += 1
        adj = [set(x) for x in base] + [set() for _ in range(14-len(P))]
        for z, center in zip(Z,parent):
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
                if passes_stars(adj,adj):
                    stats['upper_passes'] += 1
                    type_checks(adj)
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
        target_bonus = 16 - 4*K - sum(leaves[p]*d[p] for p in P)
        suffix_bound = [sum(4 if leaves[u] else 3 for u in U[j:]) for j in range(len(U)+1)]
        if suffix_bound[0] < target_bonus:
            continue
        stats['p_graphs'] += 1
        need = [5-d[p]-leaves[p] for p in P]
        sub = [frozenset(group) for count in range(len(P)+1) for group in combinations(P,count)
               if all(v not in base[u] for u,v in combinations(group,2))]

        def cross(cur, start, bonus):
            j = len(cur)
            remaining = len(U)-j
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
