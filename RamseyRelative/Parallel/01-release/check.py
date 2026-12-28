"""Finite controls for README.md. No solver, sampling or project imports."""
from itertools import combinations, product
from collections import Counter


def check_sites():
    order = 'xyzuvwt'
    edges = 'xy yz xv zv yt uv vw wt tu'.split()
    subsets = [''.join(c) for k in range(8) for c in combinations(order, k)]
    free = [S for S in subsets if not any(set(e) <= set(S) for e in edges)]
    assert len(subsets) == 128 and max(map(len, free)) == 4
    for S in free:
        swapped = S.translate(str.maketrans('xz', 'zx'))
        assert ''.join(sorted(swapped, key=order.index)) in free
    for s, d in [('y', 3), ('v', 4)]:
        nb = {c for e in edges if s in e for c in e if c != s}
        assert len(nb) == d and any(set(S) == nb for S in free)
    tests = 0
    for j in range(3):
        print('rank b-%d:' % j, ' '.join(S for S in free if len(S) == j+2))
        for H, contains_r in product(map(set, subsets), (False, True)):
            # H gives the sites whose edited rows meet the trace.
            old_x = 'x' in H or contains_r
            if j == 0 and not (old_x and 'z' in H):
                continue
            if j == 1 and not (old_x or 'z' in H):
                continue
            exact = all(H.intersection(S) for S in free if len(S) >= j+2)
            if j == 0:
                reduced = (all(H.intersection(S) for S in ('uw','yu','yw','yv','vt'))
                           and ('x' in H or set('uwt') <= H))
            elif j == 1:
                reduced = (all(H.intersection(S) for S in ('xuw','zuw','yuw'))
                           and (H.intersection('xz') or set('uwt') <= H))
            else:
                reduced = H.intersection('xzuw')
            assert bool(reduced) == exact
            tests += 1
    print('site masks:', len(subsets), 'independent:', len(free), 'trace tests:', tests)


def check_core():
    # One vacancy at most among eight matching slots and 24 guards.
    guards = [(i,j,k) for i,j,k in product(range(2),range(4),range(4))
              if max(j,k) >= 2]
    pairs = [((0,i,j),(1,1-i,1-j if j < 2 else j))
             for i,j in product(range(2), range(4))]
    high = Counter()
    for vacancy in range(-1,32):
        remaining = [p for i,p in enumerate(pairs) if i != vacancy]
        for H in map(set, product(*remaining)):
            if any((0,i,j) in H and (1,i,k) in H for g,(i,j,k) in enumerate(guards)
                   if 8+g != vacancy):
                continue
            loss = int(vacancy >= 0)
            assert len({s for s,i,j in H}) == 1
            blocked = {j for s,j in product(range(2),repeat=2)
                       if (s,0,j) in H and (s,1,j) in H}
            assert len(blocked) >= 2-loss
            high[32-loss] += 1
    print('core selections passing guard test at 32,31:', high[32], high[31])


def check_cycle():
    s = 12
    Q = range(2*s)
    for j in range(s):
        contacts = {(2*j+d) % (2*s) for d in (0,3,8,11)}
        assert not contacts.intersection((x+1) % (2*s) for x in contacts)
        assert not contacts.intersection((x+2) % (2*s) for x in contacts)
        for lost in Q:
            path = [(lost+i) % (2*s) for i in range(1,2*s)]
            assert {path.index(x) % 2 for x in contacts-{lost}} == {0,1}
    print('cycle contact tests:', s*len(Q))
    return Q


def check_slots(Q):
    # Compute unavoidable labels in witnesses for q, packet i, sign s
    # by varying the filler side and all endpoint choices.
    cycles = [set(range(5)), set(range(5,10))]
    packets = range(10)
    nonedges = [(i,j) for i,j in combinations(packets,2)
                if i//5 != j//5 or (j-i) % 5 not in (1,4)]
    a = 2
    # A slot lists the contacts at its ends other than mate and anchor.
    # A packet contact means adjacency to the entire packet.
    slots = [(('q',i),('q',j)) for i,j in combinations(Q,2)
             if j-i not in (1,len(Q)-1)]
    for i,j in nonedges:
        slots.extend([(('p',i),('p',j)), (('p',j),('p',i))])
    cores = [{('c',d,i) for i in range(40)} for d in range(2)]
    exceptions = {('e',i) for i in range(4)}
    for i in packets:
        for x in sorted(cores[1-i//5] | exceptions):
            slots.extend([(('p',i),x)]*2)
    assert len(slots) == len(Q)*(len(Q)-3)//2 + a*35 + 10*44*2
    for mask in range(1,1<<10):
        chosen = {i for i in packets if (mask>>i) & 1}
        pairs = list(combinations(sorted(chosen),2))
        if any(p not in nonedges for p in pairs):
            continue
        assert len(chosen)-len(pairs) <= 1
        for i in chosen:
            assert any(i in p and not set(p) <= chosen for p in nonedges)
    histogram = Counter()
    for s in (0,1):
        # Core indices 0..23 are guards, then eight h labels per sign.
        active = [{x for x in core if x[2] < 24 or (x[2]-24)//8 == s}
                  for core in cores]
        anchors = set.union(*active) | exceptions | {('S',0),('S',1)}
        anchors.update(('slot',l,k) for l in range(len(slots)) for k in (0,1))
        losses = Counter()
        for q in Q:
            forced = []
            for i in packets:
                selected = active[i//5] | {('q',q),('p',i)}
                unavoidable = set(active[i//5])
                for l,slot in enumerate(slots):
                    allowed = [k for k,x in enumerate(slot) if x not in selected]
                    assert allowed
                    if len(allowed) == 1:
                        unavoidable.add(('slot',l,allowed[0]))
                forced.append(unavoidable)
            # Count releases for which neither cycle retains witnesses
            # avoiding the release at all five of its indices.
            losses.update(set.intersection(*(set.union(*(forced[i] for i in cycle))
                                             for cycle in cycles)))
        assert set(losses) <= anchors and max(losses.values()) == 1
        histogram.update(losses[r] for r in anchors)
    print('local slots:',len(slots),'sign/release cases:',sum(histogram.values()),
          'losing zero/one cycle labels:',histogram[0],histogram[1])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    check_sites()
    check_core()
    check_slots(check_cycle())
