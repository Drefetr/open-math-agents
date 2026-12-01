"""Check the low-incidence contradictions for five six-spoke degree-ten highs."""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product
import json
import sys


N = 14
INDICES = range(N)
ALL = (1 << N) - 1
FLOORS = {9: 52, 10: 63, 11: 74}


def ids(mask):
    return tuple(i for i in INDICES if mask & 1 << i)


def types(row):
    return tuple((b, b - h.bit_count()) for b,h in zip(row['grade'],row['graph']))


def budgets(row, mark, support, n, r):
    adj = row['graph']
    data = types(row)
    t = support.bit_count()
    outside = ALL ^ (support | 1 << mark)
    crossed = {v: (adj[v] & support).bit_count() for v in ids(outside)}
    center = max(0,r+(adj[mark]&support).bit_count()-2)
    excess = center+sum(max(0,k-2) for k in crossed.values())
    raw = 5*(n-t)+sum(data[v][0] for v in ids(support))-excess-FLOORS[n]
    ordinary = 17*n-134-excess-sum(14-data[v][0] for v in ids(support))
    marked = 5*(n-t)+sum(data[v][1] for v in ids(support))+2-r+sum(min(k,2) for k in crossed.values())-FLOORS[n]
    return min(raw,ordinary), marked, {v: max(0,2-k) for v,k in crossed.items()}


def steps(adj, state, mark):
    n,support,r = state
    available = ALL ^ (support | 1 << mark)
    kinds = [(support, r, 1, None, 'append')]
    if n > support.bit_count():
        kinds.append((support, max(0, r-1), 2, None, 'low'))
    kinds.extend((support ^ (1 << v), r, 2, v, 'high') for v in ids(support))
    for kept,retained,cap,removed,kind in kinds:
        candidates = available if removed is None else available & adj[removed]
        pool = tuple(v for v in ids(candidates) if not adj[v] & kept)
        for num in range(cap+1):
            for add in combinations(pool,num):
                if any(adj[v] & 1 << w for v,w in combinations(add,2)):
                    continue
                choice = sum(1 << v for v in add)
                yield (n+1,kept|choice,retained),(kind,removed,choice,cap-num)


def terminals(row, mark):
    adj, data = row['graph'],types(row)
    n,r = data[mark]
    initial = n,adj[mark],r
    stack = [(initial, ())]
    while stack:
        state,trace = stack.pop()
        n,support,r = state
        cost = budgets(row,mark,support,n,r)
        if min(cost[:2]) >= 0:
            yield state, trace, cost
        if n < 11:
            stack.extend((next_state,trace+(move,)) for next_state,move in steps(adj,state,mark))


def check_incidence(row):
    degrees = types(row)
    adj = row['graph']
    marks = INDICES
    global_constraints = []
    variable_count = 0

    def new_variable():
        nonlocal variable_count
        variable_count += 1
        return variable_count

    def clause(literals):
        global_constraints.append(({}, -1, tuple(literals)))

    def counted(lits, bound, relation='<=', guard=()):
        # A true guard literal disables this upper bound.
        if relation in ('<=', '='):
            global_constraints.append((Counter(lits), bound, tuple(guard)))
        if relation in ('>=', '='):
            global_constraints.append((Counter(-v for v in lits), len(lits)-bound, tuple(guard)))

    realizations = {}
    for u in marks:
        choices = {}
        for state,trace,costs in terminals(row,u):
            n,s,r = state
            assert trace and all(low_added == 0 for _,_,_,low_added in trace)
            added = 0
            drop = []
            for kind,_,pair,_ in trace:
                if kind == 'low':
                    drop.append((pair, added))
                added |= pair
            assert len(drop) == degrees[u][1]-r and all(pair.bit_count()==2 for pair,_ in drop)
            choices[(state,added,tuple(drop))] = costs
        realizations[u] = choices

    def copy_cap(mark, mask, key, costs, cap):
        # Bound this row's multiplicity conditional on one terminal choice.
        (_,support,retained),added,drops = key
        raw,marked,free = costs
        owns = bool(mask&1<<mark)
        if not owns or mask&added:
            if owns:
                if not any(mask&pair==pair and not mask&before for pair,before in drops):
                    return 0
                cap=min(cap,1)
            hits=max(0,(mask&support).bit_count()-2)
            return min(cap,raw//hits) if hits else cap
        hits=[f for v,f in free.items() if mask&1<<v]
        return next(k for k in range(min(cap,retained),-1,-1)
                    if sum(max(0,k-f) for f in hits)<=min(raw,marked))

    row_vars = {}
    for m in range(1,ALL+1):
        if m.bit_count() > 5 or any(adj[i]&m for i in ids(m)):
            continue
        upper=min(degrees[i][1] for i in ids(m))
        for mark, choices in realizations.items():
            upper=max((copy_cap(mark,m,key,costs,upper) for key,costs in choices.items()),default=0)
            if not upper:
                break
        own=[new_variable() for _ in range(upper)]
        row_vars[m] = own
        for i,j in zip(own,own[1:]):
            clause([-j,i])

    complete = tuple((x,m) for m,lits in row_vars.items() for x in lits)
    at = {u: tuple((x,m) for x,m in complete if m & 1 << u) for u in INDICES}
    counted([x for x,_ in complete],53)
    for u,(_,c) in enumerate(degrees):
        counted([x for x,_ in at[u]],c,'=')

    choices_by_mark = {}
    for u in marks:
        accepted = []
        for key,costs in realizations[u].items():
            (n,s,r),added,drop = key
            raw,marked,free = costs
            guard = new_variable()
            accepted.append(guard)
            # These are exactly the original lows removed by this path.
            removed = [x for x,m in at[u] if m & added]
            counted(removed,len(drop),'=',(-guard,))
            for pair,before in drop:
                counted([x for x,m in at[u] if (m&pair)==pair and not m&before],1,'>=',(-guard,))

            keep = tuple((x,m) for x,m in at[u] if not m&added)
            highs = []
            for v,free_count in free.items():
                overlap = [x for x,m in keep if m&1<<v]
                for e in range(1,min(len(overlap),r,degrees[v][1])-free_count+1):
                    paid = new_variable()
                    highs.append(paid)
                    counted(overlap,free_count+e-1,guard=(-guard,paid))
            lows = [alias for x,m in complete if not m&1<<u or m&added
                    for alias in [x] * max(0,(m&s).bit_count()-2)]
            counted(highs,marked,guard=(-guard,))
            counted(highs+lows,raw,guard=(-guard,))
        clause(accepted)
        choices_by_mark[u] = tuple(accepted)

    def unit_conflict(assumptions=()):
        fixed = set(assumptions)
        while True:
            added = set()
            for terms, bound, guard in global_constraints:
                # If the count already exceeds its bound, a guard must be true.
                # If every guard is false, force any term that would exceed it.
                if any(lit in fixed for lit in guard):
                    continue
                unused = tuple(lit for lit in guard if -lit not in fixed)
                spare = bound - sum(weight for lit, weight in terms.items() if lit in fixed)
                if spare < 0:
                    if not unused:
                        return True
                    if len(unused) == 1:
                        added.add(unused[0])
                elif not unused:
                    added.update(-lit for lit, weight in terms.items()
                                 if weight > spare and lit not in fixed and -lit not in fixed)
            if any(-lit in fixed or -lit in added for lit in added):
                return True
            if added <= fixed:
                return False
            fixed.update(added)

    if unit_conflict():
        return {'rows': len(complete), 'variables': variable_count,
                'constraints': len(global_constraints), 'direct': 1}
    for mark, options in sorted(choices_by_mark.items(), key=lambda entry: len(entry[1])):
        if all(unit_conflict((choice,)) for choice in options):
            return {'rows': len(complete), 'variables': variable_count,
                    'constraints': len(global_constraints), 'split': mark, 'arms': len(options)}
    raise AssertionError("Unit closure incomplete")


def canonical(row):
    graph = row["graph"]
    degree = types(row)
    tens = {v for v in INDICES if degree[v] == (10, 6)}
    rest = set(INDICES) - tens
    assert len(tens) == 5 and all(degree[v] == (9, 7) for v in rest)
    cycle_neighbors = {v: set(ids(graph[v])) & tens for v in tens}
    assert all(len(neighbors) == 2 for neighbors in cycle_neighbors.values())
    best = None
    for v in sorted(tens):
        for w in sorted(cycle_neighbors[v]):
            cycle = [v, w]
            while len(cycle) < 5:
                (u,) = cycle_neighbors[cycle[-1]] - {cycle[-2]}
                cycle.append(u)
            assert set(cycle) == tens and v in cycle_neighbors[cycle[-1]]
            groups = defaultdict(list)
            for a in sorted(rest):
                support = sum(1 << i for i, d in enumerate(cycle) if graph[a] & 1 << d)
                groups[support].append(a)
            for parts in product(*(permutations(groups[key]) for key in sorted(groups))):
                order = tuple(cycle) + tuple(a for group in parts for a in group)
                code = tuple(sum(1 << j for j, w in enumerate(order) if graph[u] & 1 << w)
                             for u in order)
                if best is None or code < best:
                    best = code
    assert best is not None
    return best


if __name__ == '__main__':
    entries = [json.loads(line) for line in sys.stdin if line.strip()]
    grouped = Counter(canonical(row) for row in entries if "graph" in row)
    assert sorted(grouped.values()) == [2, 20, 20, 20]
    results = []
    for i, (graph, copies) in enumerate(sorted(grouped.items())):
        row = {'graph': graph, 'grade': (10,) * 5 + (9,) * 9}
        status = check_incidence(row)
        print(json.dumps({'class': i, 'copies': copies, **status}), flush=True)
        results.append(status)
    assert sorted(row['rows'] for row in results) == [94, 95, 97, 186]
    assert sum(row.get('direct', 0) for row in results) == 3
    assert [row['arms'] for row in results if 'arms' in row] == [2]
