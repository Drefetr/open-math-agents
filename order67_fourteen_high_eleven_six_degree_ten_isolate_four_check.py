"""Rooted inclusion of four grade-ten highs, one L8, and an old high of grade at most nine."""

from collections import Counter
from itertools import combinations, product
import json
import sys


F = frozenset(range(6))
X = frozenset(range(7))
ROOT = 0
OLD_F = (1, 2, 3)
CHOSEN_F = frozenset(range(1,5))
Z = 5


def skeletons(nond):
    special_leaf=3 in nond
    exchangeable=OLD_F[:-1] if special_leaf else OLD_F
    for count,v_edge,special in product(range(len(exchangeable)+1),range(2),range(2) if special_leaf else range(1)):
        end=exchangeable[:count]+((4,) if v_edge else ())+((3,) if special else ())
        if len(end)>3:
            continue
        edges=[(ROOT,i) for i in OLD_F]+[(Z,i) for i in end]
        yield tuple(frozenset(v for v in F if (u,v) in edges or (v,u) in edges) for u in sorted(F))


def modes(adj,u,nond):
    for k in (2,3,4):
        if k==3 and len(adj[u])<2 or k==4 and len(adj[u])!=3:
            continue
        for f in combinations(sorted(F-{u}),k):
            chosen=frozenset(f)
            if u==ROOT and chosen!=CHOSEN_F:
                continue
            if not adj[u]<=chosen or any(adj[v]&chosen for v in chosen) or k==2 and nond&chosen:
                continue
            outside={v:len(adj[v]&chosen) for v in F-chosen-{u}}
            if sum(max(0,d-2) for d in outside.values())<=int(k==4):
                yield chosen,outside


def cuts(adj,nond,mode):
    d_set=F-nond
    allowed=[]
    for n in range(5):
        for group in combinations(sorted(F),n):
            mask=frozenset(group)
            if any(adj[u]&mask for u in mask):
                continue
            if all(any(not chosen&mask and n <= {2:2,3:4,4:3}[len(chosen)]-len(chosen&nond)
                       and sum(max(0,h+(v in mask)-2) for v,h in outside.items())<=int(len(chosen)==4)
                       for chosen,outside in mode[u]) for u in mask&d_set):
                allowed.append(mask)

    degree=list(map(len,adj))
    first=[mask for mask in allowed if ROOT in mask]
    rest=[mask for mask in allowed if ROOT not in mask]
    def visit(columns,start):
        if len(columns)==7:
            yield tuple(columns),tuple(degree)
            return
        left=6-len(columns)
        for i,mask in enumerate(rest[start:],start):
            if not all((degree[u]+(u in mask) <= 4 <= degree[u]+(u in mask)+left if u in d_set else
                        degree[u]+(u in mask)<=10 and degree[u]+(u in mask)+left>=5) for u in F):
                continue
            for u in mask:
                degree[u]+=1
            yield from visit(columns+[mask],i)
            for u in mask:
                degree[u]-=1

    for mask in first:
        for u in mask:
            degree[u]+=1
        yield from visit([mask],0)
        for u in mask:
            degree[u]-=1


def passes(cut,heights,mark,mode):
    chosen_f,outside_f=mode
    k=len(chosen_f)
    size=4 if k==2 else 5-k
    old=frozenset(i for i,mask in enumerate(cut) if mark in mask)
    pool=[i for i in X-old if not cut[i]&chosen_f]
    if len(old)>size or any(cut[i]&chosen_f for i in old):
        return False
    deficit_f=sum(heights[u]-2 for u in chosen_f)
    for extra in combinations(pool,size-len(old)):
        chosen=tuple(sorted(old|set(extra)))
        omitted=X-set(chosen)
        f_hit=[crossings+sum(v in cut[i] for i in chosen) for v,crossings in outside_f.items()]
        hit={i:len(cut[i]&chosen_f) for i in omitted}
        base_excess=sum(max(0,h-2) for h in f_hit)+sum(max(0,h-2) for h in hit.values())
        base_shortage=(2 if k==2 else 0)+sum(max(0,2-h) for h in f_hit)+sum(max(0,2-h) for h in hit.values())
        for grades in [(9,)*size]+([(8,)] if k==4 else []):
            max_excess=10*k+sum(grades)+(0 if k==2 else 8)-56
            if max_excess<base_excess:
                continue
            delta=[8-b+len(cut[i]) for i,b in zip(chosen,grades)]
            actual_min=deficit_f+sum(delta)
            max_delta=10-deficit_f-(2 if k==2 else 0)-(size-1)
            if actual_min+base_shortage>10 or any(d>max_delta for d in delta):
                continue

            def fill(i,total_deficit,excess,shortage):
                if i==size:
                    return True
                x=chosen[i]
                maximum=max_delta-delta[i]
                minimum=max(0,1-delta[i])
                candidates=[v for v in omitted if not cut[v]&cut[x] and hit[v]<2+max_excess-excess]
                for n in range(minimum,min(maximum,len(candidates))+1):
                    for chosen_edges in combinations(candidates,n):
                        nex=excess+sum(hit[v]>=2 for v in chosen_edges)
                        ns=shortage-sum(hit[v]<2 for v in chosen_edges)
                        if nex>max_excess or total_deficit+n+ns>10:
                            continue
                        for v in chosen_edges:
                            hit[v]+=1
                        ok=fill(i+1,total_deficit+n,nex,ns)
                        for v in chosen_edges:
                            hit[v]-=1
                        if ok:
                            return True
                return False

            if fill(0,actual_min,base_excess,base_shortage):
                return True
    return False


def run(nond):
    d_set=F-nond
    totals=Counter(graphs=0,mode_graphs=0,cuts=0,root=0,all=0)
    for adj in skeletons(nond):
        totals['graphs']+=1
        mode={u:tuple(modes(adj,u,nond)) for u in d_set}
        if any(not entries for entries in mode.values()):
            continue
        totals['mode_graphs']+=1
        for cut,heights in cuts(adj,nond,mode):
            totals['cuts']+=1
            if not any(passes(cut,heights,ROOT,option) for option in mode[ROOT]):
                continue
            totals['root']+=1
            if all(any(passes(cut,heights,u,option) for option in mode[u]) for u in d_set-{ROOT}):
                totals['all']+=1
                if '--dump' in sys.argv:
                    print(json.dumps({'adj':[sorted(x) for x in adj],'cut':[sorted(x) for x in cut],'heights':heights}),flush=True)
    print(json.dumps({'nond':sorted(nond),**totals}),flush=True)
    expected = {
        (): (7, 7, 24, 24, 0), (3,): (11, 10, 3, 3, 0),
        (4,): (7, 6, 0, 0, 0), (5,): (7, 4, 0, 0, 0),
        (3, 5): (11, 6, 0, 0, 0), (4, 5): (7, 1, 0, 0, 0),
    }
    row = tuple(totals[k] for k in ("graphs", "mode_graphs", "cuts", "root", "all"))
    assert row == expected[tuple(sorted(nond))]


if __name__ == '__main__':
    for labels in ((), (3,), (4,), (5,), (3, 5), (4, 5)):
        run(frozenset(labels))
