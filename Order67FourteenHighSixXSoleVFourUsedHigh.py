"""High projections for four used positives when sole V has no passive mate."""

from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from typing import NamedTuple


X = tuple(range(6))
ACTIVE = tuple(range(6, 10))
V = 10
PASSIVE = (11, 12, 13)
TRACKED = (*ACTIVE, V)
ALL = (1 << 14) - 1
XM = (1 << 6) - 1
TYPE = {'A': (10, 7, 4), 'C': (11, 6, 4), 'D': (10, 6, -1)}


def bits(x):
    while x:
        low = x & -x
        yield low.bit_length() - 1
        x ^= low


def mask(indices):
    return sum(1 << i for i in indices)


def edge(graph, i, j):
    graph[i] |= 1 << j
    graph[j] |= 1 << i


def active_permutations(types, mate):
    return tuple(perm for perm in permutations(range(4))
                 if (mate < 0 or perm[mate] == mate) and
                 all(types[i] == types[j] for i, j in enumerate(perm)))


class Profile(NamedTuple):
    selected: int
    width: int
    delta: int
    raw_slack: int
    passive_shortage: int
    tight: int


def profile_rows(graph, b, c, old, mate):
    out = []
    for count in (2, 3, 4):
        for group in combinations(TRACKED, count):
            selected = mask(group)
            width = 6 - count
            if (V in group and width == 4) or (V not in group and width == 2):
                continue
            raw = sum(b[j]-10 for j in group)
            delta = sum(8-c[j] for j in group)
            if raw < 0 or delta > 4 or any(graph[j] & selected for j in group):
                continue
            if any(old[j-6] > 6-width for j in group):
                continue
            forced = mask(j for j in group if old[j-6] == 6-width)
            if forced.bit_count() > 2:
                continue
            passive_shortage = sum(max(0, 2-(graph[j] & selected).bit_count()) for j in PASSIVE)
            minimum_shortage = passive_shortage
            for j in TRACKED:
                if selected & (1 << j):
                    continue
                crossings = (graph[j] & selected).bit_count() + min(width,old[j-6])
                minimum_shortage += max(0,2-crossings)
            high_excess = sum(max(0,(graph[j]&selected).bit_count()-2)
                              for j in range(6,14) if not selected&(1<<j))
            if delta+minimum_shortage <= 4 and high_excess <= raw:
                out.append(Profile(selected,width,delta,raw,passive_shortage,forced))
    return tuple(out)


def generic_shapes():
    for types in combinations_with_replacement(TYPE, 4):
        bb, cc, base = zip(*(TYPE[t] for t in types))
        b = (10,)*6 + bb + (9,0,0,0)
        c = (8,)*6 + cc + (8,0,0,0)
        h = tuple(grade-spokes for grade,spokes in zip(bb,cc)) + (1,)
        for mate in (-1,*[i for i,t in enumerate(types) if types.index(t)==i]):
            symmetry = active_permutations(types,mate)
            maps = tuple(tuple(mask(p[j] for j in bits(m)) for m in range(16)) for p in symmetry)
            for passive in combinations_with_replacement(range(1,16),3):
                images = tuple(tuple(sorted(maps[i][m] for m in passive)) for i in range(len(maps)))
                if min(images) != passive:
                    continue
                stabilizer = tuple(p for p,image in zip(symmetry,images) if image == passive)
                initial = [0]*14
                for q,neighbours in zip(PASSIVE,passive):
                    for i in bits(neighbours):
                        edge(initial,q,ACTIVE[i])
                if mate >= 0:
                    edge(initial,V,ACTIVE[mate])
                edges = tuple((i,j) for i,j in combinations(range(4),2)
                              if not (initial[ACTIVE[i]]&initial[ACTIVE[j]]))
                for count in range(min(len(edges),4)+1):
                    for links in combinations(edges,count):
                        if any(tuple(sorted(tuple(sorted((p[i],p[j]))) for i,j in links)) < links
                               for p in stabilizer):
                            continue
                        graph = initial.copy()
                        for i,j in links:
                            edge(graph,ACTIVE[i],ACTIVE[j])
                        if any(graph[ACTIVE[i]]&graph[ACTIVE[j]] for i,j in links):
                            continue
                        old = tuple(d-graph[j].bit_count() for d,j in zip(h,TRACKED))
                        if min(old)<0 or sum(old)>12 or sum(old)%2:
                            continue
                        passive_h = tuple(m.bit_count() for m in passive)
                        passive_delta = tuple(max(1,d-2) for d in passive_h)
                        delta = (0,)*6 + tuple(8-spokes for spokes in cc) + (0,) + passive_delta
                        own = sum(a+sum(delta[q] for q in bits(graph[j]))
                                  for a,j in zip(base+(4,),TRACKED))
                        generic_low = sum(cc)+8+sum(max(0,6-d) for d in passive_h)
                        exclusive_cap = (265-48-generic_low)//4
                        if types.count('C') <= 2:
                            exclusive_cap = min((exclusive_cap,*[max(29,27+2*x)
                                                for t,x in zip(types,old) if t=='C']))
                        rows = profile_rows(graph,b,c,old,mate)
                        yield types,mate,tuple(graph),old,rows,106-48-own,exclusive_cap-12


def profiles_feasible(choices, old, retained_cap, delta_cap):
    if not choices or min(row.delta+row.passive_shortage for row in choices)*6 > retained_cap:
        return False
    needed = tuple(max(1,x) if j != V else x for j,x in zip(TRACKED,old))
    contributions = tuple(tuple(bool(row.selected&(1 << j)) for j in TRACKED) for row in choices)
    if any(not any(row[i] for row in contributions) and count for i,count in enumerate(needed)):
        return False

    def visit(left, least, selected, forced, used_delta, retained):
        if not left:
            return all(a>=b for a,b in zip(selected,needed))
        if any(a+left<b for a,b in zip(selected,needed)):
            return False
        for k in range(least,len(choices)):
            row = choices[k]
            new_delta = used_delta+row.delta
            new_retained = retained+row.delta+row.passive_shortage
            if new_delta>delta_cap or new_retained>retained_cap:
                continue
            now_forced = tuple(a+bool(row.tight&(1 << j)) for a,j in zip(forced,TRACKED))
            if any(a>b for a,b in zip(now_forced,old)):
                continue
            now_selected = tuple(a+b for a,b in zip(selected,contributions[k]))
            if visit(left-1,k,now_selected,now_forced,new_delta,new_retained):
                return True
        return False

    return visit(6,0,(0,)*5,(0,)*5,0,0)


def x_shapes(base, old):
    def choose(left, quota, least):
        if not left:
            if not any(quota):
                yield ()
            return
        if sum(quota)>2*left:
            return
        for size in range(least[0],left+1):
            if size>=4 and (size,-1,-1)>=least:
                for rest in choose(left-size,quota,(size,-1,-1)):
                    yield ((size,-1,-1),)+rest
            for i in range(5):
                if not quota[i]:
                    continue
                for j in range(i,5):
                    item = size,i,j
                    if item<least or not quota[j]:
                        continue
                    if i==j and (size<3 or quota[i]<2):
                        continue
                    if size==1 and base[TRACKED[i]]&(1<<TRACKED[j]):
                        continue
                    after = list(quota)
                    after[i] -= 1
                    after[j] -= 1
                    for rest in choose(left-size,tuple(after),item):
                        yield (item,)+rest

    for shape in choose(6,old,(1,-1,-1)):
        graph = list(base)
        start = 0
        for size,i,j in shape:
            last = start+size-1
            for v in range(start,last):
                edge(graph,v,v+1)
            if i<0:
                edge(graph,start,last)
            else:
                edge(graph,start,TRACKED[i])
                edge(graph,last,TRACKED[j])
            start += size
        assert all(graph[i].bit_count()==2 for i in X)
        assert tuple((graph[j]&XM).bit_count() for j in TRACKED)==old
        assert all(not graph[i]&graph[j] for i in range(14) for j in bits(graph[i]))
        yield shape,tuple(graph)


class Row(NamedTuple):
    support: int
    profiles: Profile


def x_rows(graph, profiles):
    choices = [[] for _ in X]
    for profile in profiles:
        for xgroup in combinations(X,profile.width):
            support = profile.selected | mask(xgroup)
            if any(graph[i]&support for i in xgroup):
                continue
            counts = tuple((graph[j]&support).bit_count() for j in bits(ALL^support))
            shortage = sum(max(0,2-n) for n in counts)
            excess = sum(max(0,n-2) for n in counts)
            if profile.delta+shortage>4 or excess>profile.raw_slack:
                continue
            for i in bits(XM^mask(xgroup)):
                if graph[i]&support==graph[i]:
                    choices[i].append(Row(support,profile))
    return tuple(map(tuple,choices))


def jointly_feasible(types, choices, retained_cap, delta_cap):
    good = XM | (1<<V) | mask(j for j,t in zip(ACTIVE,types) if t!='D')
    used_mask = mask(ACTIVE)

    @cache
    def compatible(i,a,j,b):
        return ((a.support & (1<<j) or b.support & (1<<i)) == 0 or
                (a.support&b.support&good).bit_count()<=2)

    def visit(remaining, history, used, delta, retained, cover):
        if not remaining:
            return tuple(sorted(history)) if used&used_mask==used_mask else None
        if any(not choices for choices in remaining.values()):
            return None
        lower_delta = delta+sum(min(r.profiles.delta for r in cc) for cc in remaining.values())
        lower_cost = retained+sum(min(r.profiles.delta+r.profiles.passive_shortage for r in cc)
                                  for cc in remaining.values())
        if lower_delta>cover or lower_cost>retained_cap:
            return None
        i = min(remaining,key=lambda j:len(remaining[j]))
        for row in remaining[i]:
            p = row.profiles
            new = {j:tuple(r for r in choices if compatible(i,row,j,r))
                   for j,choices in remaining.items() if j!=i}
            result = visit(new,history+((i,row),),used|row.support,delta+p.delta,
                           retained+p.delta+p.passive_shortage,
                           min(cover,17+2*p.width+p.delta))
            if result is not None:
                return result
        return None

    return visit(dict(zip(X,choices)),(),0,0,0,delta_cap)


class Terminal(NamedTuple):
    support: int
    low: int
    witness: int
    exclusive: int
    cost: int
    cover: int
    lost_low: int
    full_pairs: bool


FLOOR = {9:52,10:63,11:74,12:84,13:95}
RESIDUAL = {11:8,12:3,13:0}
PM = mask(PASSIVE)


@cache
def auxiliary_cuts(graph, mark, bare_degree, low_spokes, unmarked):
    out = []
    v = mark
    others = tuple(j for j in range(14) if j!=v)
    h = graph[v].bit_count()
    for n in range(max(9,bare_degree),14):
        moves = n-bare_degree
        for t in range(1,min(h+2*moves,n,13)+1):
            for group in combinations(others,t):
                support = mask(group)
                if any(graph[j]&support for j in group):
                    continue
                old_high = (graph[v]&support).bit_count()
                lost_high = h-old_high
                if lost_high>moves or t>old_high+2*moves:
                    continue
                shortened = tuple((j,(graph[j]&support).bit_count())
                                  for j in bits((ALL^support)&~(1<<v)))
                shortage = sum(max(0,2-count) for j,count in shortened)
                passive_shortage = sum(max(0,2-count) for j,count in shortened if unmarked&(1<<j))
                high_excess = sum(max(0,count-2) for j,count in shortened)
                for retained in range(low_spokes-moves+lost_high,min(low_spokes,n-t)+1):
                    allowance = 5*n+28+t-retained-FLOOR[n]
                    base_slack = 5*(n-t)-FLOOR[n]-max(0,retained+old_high-2)-high_excess
                    cover = 53 if n not in RESIDUAL else (
                        5*(n-t)-retained+RESIDUAL[n]+(14-n)*(support&XM).bit_count())
                    full_pairs = t==h+2*moves and retained==low_spokes-moves
                    out.append((support,group,retained,allowance,base_slack,shortage,passive_shortage,
                                2*moves-low_spokes+retained,cover,full_pairs))
    return tuple(out)


def auxiliary_rows(graph, b, c, v, unmarked):
    out = set()
    for support,group,retained,base_allowance,base_slack,shortage,passive_shortage,witness,cover,pairs in (
            auxiliary_cuts(graph,v,b[v],c[v],unmarked)):
        allowance = base_allowance-sum(8-c[j] for j in group)
        slack = base_slack+sum(b[j] for j in group)
        if allowance<shortage or slack<0:
            continue
        out.add(Terminal(support,min(slack,allowance-shortage),witness,
                         max(0,retained-min(allowance,slack+shortage)),
                         2*retained-allowance+passive_shortage,cover,c[v]-retained,pairs))
    return tuple(sorted(out))


@cache
def low_witness_patterns(graph, xsupports, auxiliary):
    exact = (*enumerate(xsupports),*auxiliary)
    entrant_bits = tuple((i,s&~graph[i]) for i,s in exact)
    assert all(e.bit_count()==4 for _,e in entrant_bits[:6])
    requirements = sum(entrants<<(14*i) for i,entrants in entrant_bits)
    rows = []
    for size in (3,4,5):
        for neigh in combinations(range(14),size):
            N = mask(neigh)
            if any(graph[v]&N for v in neigh):
                continue
            xhits = tuple(N&s for s in xsupports)
            if any(h.bit_count()>2 for h in xhits):
                continue
            hits = tuple((i,N&s) for i,s in exact if N&(1<<i))
            if any(h.bit_count()==1 for _,h in hits):
                continue
            variants = tuple(tuple(mask(pair)<<(14*i) for pair in combinations(bits(h),2))
                             for i,h in hits if h)
            if not variants:
                continue
            kept = mask(i for i in bits(N&XM) if not xhits[i])
            for selected in product(*variants):
                served = sum(selected)
                assert served&requirements==served
                rows.append((N,served,kept))
    by_requirement = {i:tuple(row for row in rows if row[1]&(1<<i))
                      for i in bits(requirements)}
    return requirements,by_requirement


def low_witness_feasible(graph, c, history, good, include_auxiliary):
    supports = tuple(history[i].support for i in X)
    marks = tuple(sorted(i for i in history if i>=6))
    auxiliary = tuple((i,history[i].support) for i in marks if include_auxiliary and
                      history[i].full_pairs and history[i].support&~(graph[i]|good)==0)
    requirements,options = low_witness_patterns(graph,supports,auxiliary)
    absences = tuple(history[i].lost_low for i in marks)
    remaining_slack = tuple(history[i].low for i in marks)
    # Each retained witness has >=3 high neighbors and hence is nonexclusive.
    sharing = tuple(6-history[i].exclusive for i in X)

    def visit(remaining, counts, lost_aux, slack, shared):
        if not remaining:
            return True
        domains = (tuple(row for row in options[i] if row[1]&remaining==row[1])
                   for i in bits(remaining))
        for N,served,kept in min(domains,key=len):
            nc = tuple(a+bool(N&(1<<i)) for i,a in enumerate(counts))
            if any(a>b for a,b in zip(nc,c)):
                continue
            ns = tuple(a-bool(kept&(1<<i)) for i,a in enumerate(shared))
            if min(ns)<0:
                continue
            hits = tuple((N&history[i].support).bit_count() for i in marks)
            na = tuple(a-bool(N&(1<<i) and count) for i,a,count in zip(marks,lost_aux,hits))
            nl = tuple(a-max(0,count-2) for a,count in zip(slack,hits))
            if min(na)<0 or min(nl)<0:
                continue
            if visit(remaining^served,nc,na,nl,ns):
                return True
        return False

    return visit(requirements,(0,)*14,absences,remaining_slack,sharing)


def typed_joint(types, graph, x_options, passive_c, mark_passives=False):
    b = (10,)*6 + tuple(TYPE[t][0] for t in types) + (9,) + tuple(
        graph[j].bit_count()+cj for j,cj in zip(PASSIVE,passive_c))
    c = (8,)*6 + tuple(TYPE[t][1] for t in types) + (8,) + passive_c
    cap = (265-sum(c))//4
    extra = tuple(j for j in PASSIVE if mark_passives and b[j]>=9)
    auxiliary_marks = (*TRACKED,*extra)
    unmarked = PM^mask(extra)
    choices = {i:tuple(Terminal(row.support,0,2,2+p.delta,
                               8+p.delta+sum(max(0,2-(row.support&graph[j]).bit_count())
                                             for j in bits(unmarked)),
                               29+2*p.width+p.delta,2,True)
                       for row in x_options[i] for p in (row.profiles,))
               for i in X}
    for v in auxiliary_marks:
        choices[v] = auxiliary_rows(graph,b,c,v,unmarked)

    good = XM | (1<<V) | mask(j for j,t in zip(ACTIVE,types) if t!='D')
    good |= mask(j for j in extra if (b[j],c[j])==(10,7))
    used_mask = mask(ACTIVE)

    @cache
    def compatible(i,a,j,b):
        common = (a.support&b.support&good).bit_count()
        return ((not (a.support&(1<<j)) or common <= a.low+b.witness) and
                (not (b.support&(1<<i)) or common <= b.low+a.witness))

    visited_without_witness = False
    visited_without_aux_witness = False
    def visit(current,history,used,cost,excl,x_excl,cover):
        nonlocal visited_without_witness,visited_without_aux_witness
        if not current:
            if (used&used_mask!=used_mask or cost>106 or excl>cap or x_excl>cover):
                return False
            visited_without_witness = True
            assert 'D' not in types, 'The exact low witness rows require low-good X choices'
            if not low_witness_feasible(graph,c,history,good,False):
                return False
            visited_without_aux_witness = True
            return low_witness_feasible(graph,c,history,good,True)
        if any(not cc for cc in current.values()):
            return False
        all_minima = tuple((i,min(r.exclusive for r in cc)) for i,cc in current.items())
        if excl+sum(v for _,v in all_minima)>cap:
            return False
        if x_excl+sum(v for i,v in all_minima if i<6)>cover:
            return False
        if cost+sum(min(r.cost for r in cc) for cc in current.values())>106:
            return False
        i = min(current,key=lambda j:len(current[j]))
        for a in current[i]:
            new = {j:tuple(r for r in cc if compatible(i,a,j,r))
                   for j,cc in current.items() if j!=i}
            if visit(new,{**history,i:a},used|a.support if i<6 else used,cost+a.cost,
                     excl+a.exclusive,x_excl+(a.exclusive if i<6 else 0),min(cover,a.cover)):
                return True
        return False

    missing = tuple(v for v in auxiliary_marks if not choices[v])
    survives = not missing and visit(choices,{},0,0,0,0,53)
    return survives,missing,visited_without_witness,visited_without_aux_witness


def main():
    stats = Counter()
    survivors = Counter()
    last = []
    for types,mate,graph,old,rows,retained_cap,delta_cap in generic_shapes():
        stats['generic'] += 1
        if not rows:
            continue
        stats['any profile'] += 1
        if profiles_feasible(rows,old,retained_cap,delta_cap):
            stats['aggregate'] += 1
            survivors[(types,mate<0)] += 1
            details = Counter()
            for shape,full in x_shapes(graph,old):
                details['graphs'] += 1
                choices = x_rows(full,rows)
                if not all(choices):
                    continue
                details['all local'] += 1
                terminal = jointly_feasible(types,choices,retained_cap,delta_cap)
                if terminal is not None:
                    details['joint'] += 1
                    cd = tuple(tuple(cj for cj in range(8) if 6<=cj+full[j].bit_count()<=10)
                               for j in PASSIVE)
                    for labels in product(*cd):
                        details['labels'] += 1
                        survives,missing,unmatched,xwitness = typed_joint(types,full,choices,labels)
                        if missing:
                            details['empty aux'] += 1
                        if unmatched:
                            details['typed joint'] += 1
                        if xwitness:
                            details['X witness'] += 1
                        if survives:
                            details['witness joint'] += 1
                            if typed_joint(types,full,choices,labels,mark_passives=True)[0]:
                                details['extra marks'] += 1
                                domains = tuple(tuple(r.support for r in options) for options in choices)
                                last.append((types,mate,shape,full,labels,domains))
            stats.update(details)
            print('SHAPE',types,mate,tuple(graph[j] for j in range(6,14)),old,
                  retained_cap,delta_cap,dict(details),flush=True)
    print(dict(stats))
    print(dict(sorted(survivors.items())))
    graph = (258,5,258,528,40,528,7168,14336,8197,8232,64,192,192,896)
    domains = ((490,), (237,725), (490,), (725,), (237,490), (725,))
    assert dict(stats)=={'generic':44317,'any profile':2543,'aggregate':9,'graphs':133,
                         'all local':17,'joint':15,'labels':1785,'empty aux':1731,
                         'typed joint':7,'X witness':6,'witness joint':4,'extra marks':1}
    assert last==[(('A',)*4,0,((3,2,2),(3,3,3)),graph,(7,7,6),domains)]
    print('Reduced to one explicitly described AAAA projection and label',last[0][-2:])


if __name__ == '__main__':
    main()
