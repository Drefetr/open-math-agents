"""Necessary high projections with six used positives and sole V."""

import argparse
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from typing import NamedTuple


X = tuple(range(6))
ACTIVE = tuple(range(6, 12))
V = 12
PASSIVE = (13,)
TRACKED = (*ACTIVE, V)
ALL = (1 << 14) - 1
XM = (1 << 6) - 1
TYPE = {'A': (10, 7, 4), 'B': (9, 7, -1), 'C': (11, 6, 4), 'D': (10, 6, -1)}
Q_MATE = -2
X_MATE = -1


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


class Profile(NamedTuple):
    selected: int
    width: int
    delta: int
    raw_slack: int
    passive_shortage: int
    tight: int


def passive_labels(h):
    return tuple(c for c in range(8) if 6<=h+c<=10 or (h,c)==(5,6))


def profile_rows(graph, b, c, old, mate):
    out = []
    for count in (1, 2, 3, 4):
        for group in combinations(TRACKED, count):
            selected = mask(group)
            width = 6 - count
            if (V in group and width==5) or (V not in group and (width==2 or mate==Q_MATE)):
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


@cache
def active_skeletons():
    pairs = tuple(combinations(range(len(ACTIVE)),2))
    pair_index = {p:i for i,p in enumerate(pairs)}
    perms = tuple(permutations(range(len(ACTIVE))))
    edge_maps = tuple(tuple(1<<pair_index[tuple(sorted((p[i],p[j])))] for i,j in pairs)
                      for p in perms)
    masks = set(range(1<<len(pairs)))
    representatives = []
    for encoded in range(1<<len(pairs)):
        if encoded not in masks:
            continue
        chosen = tuple(bits(encoded))
        links = tuple(pairs[i] for i in chosen)
        graph = [0]*len(ACTIVE)
        for i,j in links:
            edge(graph,i,j)
        if any(graph[i]&graph[j] for i,j in links):
            continue
        copies = tuple(sum(trans[i] for i in chosen) for trans in edge_maps)
        masks.difference_update(copies)
        stabilizer = tuple(p for p,cp in zip(perms,copies) if cp==encoded)
        representatives.append((links,tuple(graph),stabilizer))
    assert len(representatives)==38
    return tuple(representatives)


def generic_shapes(mode):
    q, = PASSIVE
    for links,small,aut in active_skeletons():
        for q_mask in range(mode!='passive',1<<len(ACTIVE)):
            q_neigh = tuple(bits(q_mask))
            if any(small[i]&q_mask for i in q_neigh):
                continue
            copied = tuple(mask(p[i] for i in q_neigh) for p in aut)
            if min(copied)!=q_mask:
                continue
            fixing_q = tuple(p for p,cp in zip(aut,copied) if cp==q_mask)
            mates = (Q_MATE,) if mode=='passive' else (X_MATE,*range(len(ACTIVE)))
            for mate in mates:
                if mate>=0 and any(p[mate]<mate for p in fixing_q):
                    continue
                stabilizer = tuple(p for p in fixing_q if mate<0 or p[mate]==mate)
                graph = [0]*14
                for i,j in links:
                    edge(graph,ACTIVE[i],ACTIVE[j])
                for i in q_neigh:
                    edge(graph,q,ACTIVE[i])
                if mate==Q_MATE:
                    edge(graph,V,q)
                elif mate>=0:
                    edge(graph,V,ACTIVE[mate])
                degrees = tuple(graph[i].bit_count() for i in TRACKED)
                q_degree = graph[q].bit_count()
                q_labels = passive_labels(q_degree)
                if not q_labels:
                    continue
                local_types = tuple(tuple(t for t,(b,c,_) in TYPE.items()
                                          if b-c>=degrees[i] and
                                          (t!='B' or mode!='passive') and
                                          (t not in 'BD' or mode=='passive' or i in q_neigh))
                                    for i in range(len(ACTIVE)))
                for types in product(*local_types):
                    if types.count('B')>1:
                        continue
                    bb,cc,base = zip(*(TYPE[t] for t in types))
                    h = tuple(grade-spokes for grade,spokes in zip(bb,cc))+(1,)
                    old = tuple(d-g for d,g in zip(h,degrees))
                    if sum(old)>12 or sum(old)%2:
                        continue
                    if any(tuple(types[j] for j in p)<types for p in stabilizer):
                        continue
                    b = (10,)*6+bb+(9,0)
                    c = (8,)*6+cc+(8,0)
                    d = (0,)*6+tuple(8-spokes for spokes in cc)+(0,min(4,8-max(q_labels)))
                    own = sum(a+sum(d[j] for j in bits(graph[i])) for a,i in zip(base+(4,),TRACKED))
                    generic_low = sum(cc)+8+min(q_labels)
                    exclusive_cap = (265-48-generic_low)//4
                    if types.count('C')+(q_degree==5)<=2:
                        exclusive_cap = min((exclusive_cap,*[max(29,27+2*x)
                                            for t,x in zip(types,old) if t=='C']))
                    retained_cap = 106-48-own
                    need = tuple(max(1,x) for x in old[:-1])
                    dx = sum(d[i]*m for i,m in zip(ACTIVE,need))
                    rx = (6 if mode=='passive' else 12)+sum(
                        (d[i]-bool(graph[i]&(1<<q)))*m for i,m in zip(ACTIVE,need))
                    if dx>exclusive_cap-12 or rx>retained_cap:
                        yield types,mate,tuple(graph),old,(),retained_cap,exclusive_cap-12
                        continue
                    rows = profile_rows(graph,b,c,old,mate)
                    yield types,mate,tuple(graph),old,rows,retained_cap,exclusive_cap-12


def profiles_feasible(types, choices, old, retained_cap, delta_cap):
    if not choices or min(row.delta+row.passive_shortage for row in choices)*6 > retained_cap:
        return False
    needed = tuple(max(1,x) if j != V else x for j,x in zip(TRACKED,old))
    width5_good = mask(j for j,t in zip(ACTIVE,types) if t in 'AC')
    contributions = tuple(tuple(bool(row.selected&(1 << j)) for j in TRACKED) for row in choices)
    if any(not any(row[i] for row in contributions) and count for i,count in enumerate(needed)):
        return False

    def visit(left, least, selected, forced, used_delta, retained, widest, root_a):
        if not left:
            return all(a>=b for a,b in zip(selected,needed))
        if any(a+left<b for a,b in zip(selected,needed)):
            return False
        for k in range(least,len(choices)):
            row = choices[k]
            if root_a and (row.width>=4 or (row.width==3 and row.selected&root_a&width5_good)):
                continue
            if row.width==5 and widest>=4:
                continue
            if row.width==5 and left!=6:
                continue
            new_delta = used_delta+row.delta
            new_retained = retained+row.delta+row.passive_shortage
            if new_delta>delta_cap or new_retained>retained_cap:
                continue
            now_forced = tuple(a+bool(row.tight&(1 << j)) for a,j in zip(forced,TRACKED))
            if any(a>b for a,b in zip(now_forced,old)):
                continue
            now_selected = tuple(a+b for a,b in zip(selected,contributions[k]))
            if visit(left-1,k,now_selected,now_forced,new_delta,new_retained,
                     max(widest,row.width),row.selected if row.width==5 else root_a):
                return True
        return False

    zeros = (0,)*len(TRACKED)
    return visit(6,0,zeros,zeros,0,0,0,0)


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
            for i in range(len(TRACKED)):
                if not quota[i]:
                    continue
                for j in range(i,len(TRACKED)):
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


def joint_families(types, choices, retained_cap, delta_cap):
    good = XM | (1<<V) | mask(j for j,t in zip(ACTIVE,types) if t in 'AC')
    used_mask = mask(ACTIVE)

    @cache
    def compatible(i,a,j,b):
        return ((a.support & (1<<j) or b.support & (1<<i)) == 0 or
                (a.support&b.support&good).bit_count()<=2)

    def visit(remaining, history, used, delta, retained, cover):
        if not remaining:
            if used&used_mask==used_mask:
                yield tuple(row for _,row in sorted(history))
            return
        if any(not choices for choices in remaining.values()):
            return
        lower_delta = delta+sum(min(r.profiles.delta for r in cc) for cc in remaining.values())
        lower_cost = retained+sum(min(r.profiles.delta+r.profiles.passive_shortage for r in cc)
                                  for cc in remaining.values())
        if lower_delta>cover or lower_cost>retained_cap:
            return
        i = min(remaining,key=lambda j:len(remaining[j]))
        for row in remaining[i]:
            p = row.profiles
            new = {j:tuple(r for r in choices if compatible(i,row,j,r))
                   for j,choices in remaining.items() if j!=i}
            yield from visit(new,history+((i,row),),used|row.support,delta+p.delta,
                             retained+p.delta+p.passive_shortage,
                             min(cover,17+2*p.width+p.delta))

    return visit(dict(zip(X,choices)),(),0,0,0,delta_cap)


class Terminal(NamedTuple):
    support: int
    low: int
    witness: int
    cost: int
    cover: int


FLOOR = {9:52,10:63,11:74,12:84,13:95}
RESIDUAL = {11:8,12:3,13:0}
PM = mask(PASSIVE)


@cache
def auxiliary_cuts(graph, mark, bare_degree, low_spokes):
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
                passive_shortage = sum(max(0,2-count) for j,count in shortened if PM&(1<<j))
                high_excess = sum(max(0,count-2) for j,count in shortened)
                for retained in range(low_spokes-moves+lost_high,min(low_spokes,n-t)+1):
                    allowance = 5*n+28+t-retained-FLOOR[n]
                    base_slack = 5*(n-t)-FLOOR[n]-max(0,retained+old_high-2)-high_excess
                    cover = 53 if n not in RESIDUAL else (
                        5*(n-t)-retained+RESIDUAL[n]+(14-n)*(support&XM).bit_count())
                    out.append((support,group,retained,allowance,base_slack,shortage,passive_shortage,
                                2*moves-low_spokes+retained,cover))
    return tuple(out)


def auxiliary_rows(graph, b, c, v):
    out = set()
    for support,group,retained,base_allowance,base_slack,shortage,passive_shortage,witness,cover in (
            auxiliary_cuts(graph,v,b[v],c[v])):
        allowance = base_allowance-sum(8-c[j] for j in group)
        slack = base_slack+sum(b[j] for j in group)
        if allowance<shortage or slack<0:
            continue
        out.add(Terminal(support,min(slack,allowance-shortage),witness,
                         2*retained-allowance+passive_shortage,cover))
    return tuple(sorted(out))


def classify_family(graph, family):
    active_mask = mask(ACTIVE)
    q, = PASSIVE
    mate, = tuple(bits(graph[V]&active_mask))
    assert graph[q]==active_mask^(1<<mate)
    widths = tuple(row.profiles.width for row in family)
    x_edges = tuple((i,j) for i,j in combinations(X,2) if graph[i]&(1<<j))
    if widths==(4,)*6:
        assert not x_edges
        assert all((graph[i]&active_mask)==0 for i in ACTIVE)
        pairs = {key:mask(i for i in X if graph[i]==key) for key in {graph[i] for i in X}}
        assert len(pairs)==3 and all(k.bit_count()==a.bit_count()==2 for k,a in pairs.items())
        assert mask([i for pair in pairs for i in bits(pair)])==active_mask
        for i,row in enumerate(family):
            assert row.support==(XM^pairs[graph[i]])|graph[i]
        return 'paired'
    assert sorted(widths)==[3,3,3,3,3,5]
    assert len(x_edges)==1
    a = widths.index(5)
    assert a in x_edges[0]
    u, = tuple(j for j in x_edges[0] if j!=a)
    root_a, = tuple(bits(family[a].support&active_mask))
    assert graph[root_a]==mask((q,a,mate))
    assert graph[mate]==mask((V,root_a,u))
    assert graph[a]==mask((root_a,u)) and graph[u]==mask((mate,a))
    narrow = tuple(i for i in X if i!=a and i!=u)
    pairs = {key:mask(i for i in narrow if graph[i]==key) for key in {graph[i] for i in narrow}}
    assert len(pairs)==2 and all(k.bit_count()==b.bit_count()==2 for k,b in pairs.items())
    assert mask([i for pair in pairs for i in bits(pair)])==active_mask^mask((mate,root_a))
    allowed = tuple((1<<a)|(1<<mate)|key|(XM^mask((a,u))^group) for key,group in pairs.items())
    for i in narrow:
        expected = (1<<a)|(1<<mate)|graph[i]|(XM^mask((a,u))^pairs[graph[i]])
        assert family[i].support==expected
    assert family[u].support in allowed
    assert family[a].support==(XM^(1<<a))|(1<<root_a)
    return 'wide'


def retained_total(graph, family, q_c):
    q, = PASSIVE
    q_b = graph[q].bit_count()+q_c
    b = (10,)*12+(9,q_b)
    c = (8,)*6+(7,)*6+(8,q_c)
    good = XM|mask(TRACKED)
    if (q_b,q_c) in ((10,7),(11,6)):
        good |= 1<<q
    exclusive = sum(2+row.profiles.delta for row in family)
    result = sum(8+row.profiles.delta+row.profiles.passive_shortage for row in family)
    for v in TRACKED:
        choices = []
        for aux in auxiliary_rows(graph,b,c,v):
            if aux.cover<exclusive:
                continue
            for x,row in enumerate(family):
                common = (row.support&aux.support&good).bit_count()
                if row.support&(1<<v) and common>aux.witness:
                    break
                if aux.support&(1<<x) and common>aux.low+2:
                    break
            else:
                choices.append(aux.cost)
        if not choices:
            return None
        result += min(choices)
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('mode',choices=('passive','nonpassive'))
    parser.add_argument('--stage',choices=('generic','joint','typed'),default='typed')
    parser.add_argument('--verbose',action='store_true')
    args = parser.parse_args()
    stats = Counter()
    aggregate_types = Counter()
    exact_types = Counter()
    family_classes = Counter()
    charge_tables = {}
    for types,mate,graph,old,rows,retained_cap,delta_cap in generic_shapes(args.mode):
        stats['generic'] += 1
        if not rows:
            continue
        stats['any profile'] += 1
        label = ''.join(sorted(types))
        if profiles_feasible(types,rows,old,retained_cap,delta_cap):
            stats['aggregate'] += 1
            aggregate_types[label] += 1
            if args.stage=='generic':
                continue
            details = Counter()
            for shape,full in x_shapes(graph,old):
                details['graphs'] += 1
                choices = x_rows(full,rows)
                if not all(choices):
                    continue
                details['all local'] += 1
                families = tuple(joint_families(types,choices,retained_cap,delta_cap))
                if not families:
                    continue
                details['joint'] += 1
                exact_types[label] += 1
                if args.stage=='joint':
                    continue
                assert types==('A',)*len(ACTIVE)
                for family in families:
                    family_class = classify_family(full,family)
                    family_classes[family_class] += 1
                    labels = passive_labels(full[PASSIVE[0]].bit_count())
                    assert labels==(1,2,3,4,5,6)
                    table = tuple(retained_total(full,family,c) for c in labels)
                    assert all(cost is None or cost>106 for cost in table)
                    assert charge_tables.setdefault(family_class,table)==table
                    details['charge probes'] += len(labels)
            stats.update(details)
            if args.verbose:
                print('SHAPE',types,mate,tuple(graph[j] for j in range(6,14)),old,
                      retained_cap,delta_cap,dict(details),flush=True)
    print(dict(stats))
    print('aggregate',dict(sorted(aggregate_types.items())))
    print('exact',dict(sorted(exact_types.items())))
    if args.stage=='typed':
        print('families',dict(sorted(family_classes.items())))
        print('minimum charges',dict(sorted(charge_tables.items())))
        if args.mode=='passive':
            assert dict(stats)=={'generic':43785,'any profile':4929}
            assert not family_classes and not charge_tables
        else:
            assert dict(stats)=={'generic':91652,'any profile':3005,'aggregate':29,
                                 'graphs':1942,'all local':21,'joint':18,'charge probes':126}
            assert family_classes=={'paired':15,'wide':6}
            assert charge_tables=={'paired':(125,)*6,'wide':(129,129,129,121,117,113)}
        print('Verified zero survivors')


if __name__ == '__main__':
    main()
