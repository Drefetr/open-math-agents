"""Necessary high projections with seven used positives and sole V."""

import argparse
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from typing import NamedTuple


X = tuple(range(6))
ACTIVE = tuple(range(6, 13))
V = 13
TRACKED = (*ACTIVE, V)
ALL = (1 << 14) - 1
XM = (1 << 6) - 1
TYPE = {'A': (10, 7, 4), 'B': (9, 7, -1), 'C': (11, 6, 4), 'D': (10, 6, -1)}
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
    tight: int


def profile_rows(graph, b, c, old, pairs):
    out = []
    for count in range(1+bool(pairs),5):
        for group in combinations(TRACKED, count):
            selected = mask(group)
            width = 6 - count
            if (V in group and width==5) or (V not in group and width==2):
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
            minimum_shortage = 0
            for j in TRACKED:
                if selected & (1 << j):
                    continue
                crossings = (graph[j] & selected).bit_count() + min(width,old[j-6])
                minimum_shortage += max(0,2-crossings)
            high_excess = sum(max(0,(graph[j]&selected).bit_count()-2)
                              for j in range(6,14) if not selected&(1<<j))
            if delta+minimum_shortage <= 4 and high_excess <= raw:
                out.append(Profile(selected,width,delta,raw,forced))
    return tuple(out)


@cache
def active_skeletons():
    pairs = tuple(combinations(range(len(ACTIVE)),2))
    pair_index = {p:i for i,p in enumerate(pairs)}
    perms = tuple(permutations(range(len(ACTIVE))))
    edge_maps = tuple(tuple(1<<pair_index[tuple(sorted((p[i],p[j])))] for i,j in pairs)
                      for p in perms)
    masks = set()
    graph = [0]*len(ACTIVE)

    def labeled(last, encoded):
        if last==len(ACTIVE):
            masks.add(encoded)
            return
        for n in range(1<<last):
            neighbors = tuple(bits(n))
            if any(graph[v]&n for v in neighbors):
                continue
            for v in neighbors:
                graph[v] |= 1<<last
            graph[last] = n
            labeled(last+1,encoded|sum(1<<pair_index[v,last] for v in neighbors))
            for v in neighbors:
                graph[v] ^= 1<<last
            graph[last] = 0

    labeled(0,0)
    representatives = []
    for encoded in sorted(masks):
        if encoded not in masks:
            continue
        chosen = tuple(bits(encoded))
        links = tuple(pairs[i] for i in chosen)
        copies = tuple(sum(trans[i] for i in chosen) for trans in edge_maps)
        masks.difference_update(copies)
        stabilizer = tuple(p for p,cp in zip(perms,copies) if cp==encoded)
        representatives.append((links,stabilizer))
    assert len(representatives)==107
    return tuple(representatives)


def type_multisets(pairs):
    if pairs==0:
        yield (7,0,0,0)
        return
    for d in range(pairs%2,8-2*pairs,2):
        yield (7-2*pairs-d,pairs,pairs,d)


def labelings(domains, target):
    alphabet = tuple(TYPE)

    def extend(first, remaining, prefix):
        if first==len(domains):
            yield prefix
            return
        for i in domains[first]:
            if remaining[i]:
                counts = remaining[:i]+(remaining[i]-1,)+remaining[i+1:]
                yield from extend(first+1,counts,prefix+(alphabet[i],))

    return extend(0,target,())


def generic_shapes(pairs):
    alphabet = tuple(TYPE)
    for links,aut in active_skeletons():
        if pairs==0:
            mates = range(len(ACTIVE))
        elif pairs==1:
            mates = (X_MATE,*range(len(ACTIVE)))
        else:
            mates = (X_MATE,)
        for mate in mates:
            if mate>=0 and any(p[mate]<mate for p in aut):
                continue
            fixing = tuple(p for p in aut if mate<0 or p[mate]==mate)
            graph = [0]*14
            for i,j in links:
                edge(graph,ACTIVE[i],ACTIVE[j])
            if mate>=0:
                edge(graph,V,ACTIVE[mate])
            degrees = tuple(graph[i].bit_count() for i in TRACKED)
            domains = tuple(tuple(i for i,t in enumerate(alphabet)
                                  if TYPE[t][0]-TYPE[t][1]>=degrees[j] and
                                  (j!=mate or not pairs or t in 'BC'))
                            for j in range(len(ACTIVE)))
            for target in type_multisets(pairs):
                for types in labelings(domains,target):
                    bb,cc,base = zip(*(TYPE[t] for t in types))
                    h = tuple(grade-spokes for grade,spokes in zip(bb,cc))+(1,)
                    old = tuple(d-g for d,g in zip(h,degrees))
                    if sum(old)>12 or sum(old)%2:
                        continue
                    if any(tuple(types[j] for j in p)<types for p in fixing):
                        continue
                    b = (10,)*6+bb+(9,)
                    c = (8,)*6+cc+(8,)
                    delta = (0,)*6+tuple(8-spokes for spokes in cc)+(0,)
                    own = sum(a+sum(delta[j] for j in bits(graph[i])) for a,i in zip(base+(4,),TRACKED))
                    retained_cap = 106-48-own
                    exclusive_cap = (265-sum(c))//4
                    if 0<pairs<=2:
                        exclusive_cap = min((exclusive_cap,*[max(29,27+2*x)
                                            for t,x in zip(types,old) if t=='C']))
                    need = tuple(max(1,x) for x in old[:-1])
                    dx = sum(delta[i]*m for i,m in zip(ACTIVE,need))
                    if dx>min(exclusive_cap-12,retained_cap):
                        yield types,mate,tuple(graph),old,(),retained_cap,exclusive_cap-12
                        continue
                    rows = profile_rows(graph,b,c,old,pairs)
                    yield types,mate,tuple(graph),old,rows,retained_cap,exclusive_cap-12


def profiles_feasible(types, choices, old, retained_cap, delta_cap):
    cap = min(retained_cap,delta_cap)
    if not choices or min(row.delta for row in choices)*6>cap:
        return False
    needed = tuple(max(1,x) if j != V else x for j,x in zip(TRACKED,old))
    width5_good = mask(j for j,t in zip(ACTIVE,types) if t in 'AC')
    primes = mask(j for j,t in zip(ACTIVE,types) if t=='B')
    elevens = mask(j for j,t in zip(ACTIVE,types) if t=='C')
    contributions = tuple(tuple(bool(row.selected&(1 << j)) for j in TRACKED) for row in choices)
    if any(not any(row[i] for row in contributions) and count for i,count in enumerate(needed)):
        return False

    def visit(left, least, selected, forced, used_delta, root_a, nonfour, mates):
        if not left:
            return (primes or nonfour) and all(a>=b for a,b in zip(selected,needed))
        if any(a+left<b for a,b in zip(selected,needed)):
            return False
        for k in range(least,len(choices)):
            row = choices[k]
            if root_a and (row.width>=4 or (row.width==3 and row.selected&root_a&width5_good)):
                continue
            if row.width==5 and left!=6:
                continue
            now_mates = mates
            if row.selected&primes:
                pair = row.selected&primes,row.selected&elevens
                assert pair[0].bit_count()==pair[1].bit_count()==1
                if pair not in mates:
                    if any(b==pair[0] or c==pair[1] for b,c in mates):
                        continue
                    now_mates = mates+(pair,)
            new_delta = used_delta+row.delta
            if new_delta>cap:
                continue
            now_forced = tuple(a+bool(row.tight&(1 << j)) for a,j in zip(forced,TRACKED))
            if any(a>b for a,b in zip(now_forced,old)):
                continue
            now_selected = tuple(a+b for a,b in zip(selected,contributions[k]))
            if visit(left-1,k,now_selected,now_forced,new_delta,
                     row.selected if row.width==5 else root_a,nonfour or row.width!=4,now_mates):
                return True
        return False

    zeros = (0,)*len(TRACKED)
    return visit(6,0,zeros,zeros,0,0,False,())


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


def every_x_has_option(graph, profiles):
    covered = 0
    for profile in profiles:
        for xgroup in combinations(X,profile.width):
            xmask = mask(xgroup)
            support = profile.selected|xmask
            if any(graph[i]&support for i in xgroup):
                continue
            counts = tuple((graph[j]&support).bit_count() for j in bits(ALL^support))
            shortage = sum(max(0,2-n) for n in counts)
            excess = sum(max(0,n-2) for n in counts)
            if profile.delta+shortage>4 or excess>profile.raw_slack:
                continue
            for i in bits((XM^xmask)&~covered):
                if graph[i]&support==graph[i]:
                    covered |= 1<<i
            if covered==XM:
                return True
    return False


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('pairs',choices=(0,1,2,3),type=int)
    args = parser.parse_args()
    stats = Counter()
    aggregate_types = Counter()
    residual = []
    for types,mate,graph,old,rows,retained_cap,delta_cap in generic_shapes(args.pairs):
        stats['generic'] += 1
        if not rows:
            continue
        stats['any profile'] += 1
        if not profiles_feasible(types,rows,old,retained_cap,delta_cap):
            continue
        stats['aggregate'] += 1
        label = ''.join(sorted(types))
        aggregate_types[label] += 1
        for shape,full in x_shapes(graph,old):
            stats['graphs'] += 1
            if every_x_has_option(full,rows):
                residual.append((types,mate,shape,full))
    print(dict(stats))
    print('aggregate',dict(sorted(aggregate_types.items())))
    expected = (
        {'generic':192,'any profile':171,'aggregate':16,'graphs':1837},
        {'generic':22836,'any profile':9899,'aggregate':3,'graphs':304},
        {'generic':6551,'any profile':1985},
        {'generic':741,'any profile':158},
    )
    assert dict(stats)==expected[args.pairs]
    assert dict(aggregate_types)==({'AAAAAAA':16},{'AAAABCD':3},{},{})[args.pairs]
    assert not residual,residual
    print('Verified zero survivors')


if __name__ == '__main__':
    main()
