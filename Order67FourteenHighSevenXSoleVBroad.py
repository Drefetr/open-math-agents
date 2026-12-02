"""Replay selected roots of seven exact twelves with one lower eight-spoke leaf."""

import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from typing import NamedTuple


X = tuple(range(7))
V = (7,)
OTHER = tuple(range(8, 14))
H = tuple(range(14))
ALL = (1 << 14) - 1
X_MASK = (1 << 7) - 1
V_MASK = 1 << 7
KINDS = dict(A=(10,7), R=(9,7), D=(10,6), C=(11,6), P=(11,5), Q=(10,5))
TYPE_DEGREE = {kind: b-c for kind, (b,c) in KINDS.items()}


class Profile(NamedTuple):
    x: int
    z: int
    types: str
    shortage: int
    excess: int
    slack: int


def profiles():
    for z in (0,1):
        for u in range(5):
            x = 6-z-u
            for types in combinations_with_replacement(KINDS, u):
                surplus = 10*x+9*z+sum(KINDS[k][0] for k in types)-60
                deficit = sum(8-KINDS[k][1] for k in types)
                for shortage in range(1-z,5-deficit):
                    excess = surplus+deficit+shortage-4
                    if 0<=excess<=surplus:
                        name = f"{x}{'L'*z}{''.join(types)}:{shortage}"
                        yield name, Profile(x,z,''.join(types),shortage,excess,surplus-excess)


PROFILES = dict(profiles())
BROAD = tuple(key for key, p in PROFILES.items() if p.x>=5)
TESTED_ROOTS = (*BROAD, '4RC:1')
assert len(PROFILES) == 19 and [key for key, p in PROFILES.items() if p.slack] == ['5C:1']
EXPECTED = {
    '6:4': (4, 23490, 69, 240335, 240334, 0, 1, 4),
    '5A:3': (6, 119620, 1340, 355521, 355508, 0, 13, 30),
    '5D:2': (3, 53850, 616, 62364, 62363, 0, 1, 2),
    '5C:1': (1, 10120, 127, 3763, 3763, 0, 0, 0),
    '5C:2': (3, 119770, 1314, 54549, 54549, 0, 0, 0),
    '5P:1': (1, 18810, 222, 2361, 2361, 0, 0, 0),
    '5Q:1': (1, 10120, 127, 3763, 3763, 0, 0, 0),
    '4RC:1': (1, 22825, 1156, 9185, 9185, 0, 0, 0),
}
COUNTS = ('row_patterns', 'column_normalized', 'cuts', 'graphs',
          'terminal', 'overlap', 'witness_cut', 'high_assignments')
INDEX = {}
for p in PROFILES.values():
    key = (p.x,p.z,tuple(sorted(TYPE_DEGREE[k] for k in p.types)),p.shortage,p.excess)
    INDEX.setdefault(key,[]).append(p)
COARSE = {key[:3] for key in INDEX}
NARROW_INDEX = {
    key: tuple(p for p in choices if p.x in (3, 4) and 'P' not in p.types and p.shortage + p.slack >= 1)
    for key, choices in INDEX.items()
}
NARROW_INDEX = {key: choices for key, choices in NARROW_INDEX.items() if choices}
NARROW_COARSE = {key[:3] for key in NARROW_INDEX}
assert sum(map(len, NARROW_INDEX.values())) == 7


class Support(NamedTuple):
    mask: int
    good: int
    c: int
    q: int
    slack: int


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def mask_of(indices):
    return sum(1 << v for v in indices)


def make_row_maps(row_types):
    by_type = tuple(tuple(i for i, kind in enumerate(row_types) if kind == k)
                    for k in sorted(set(row_types)))
    result = []
    for new_positions in product(*(permutations(group) for group in by_type)):
        permutation = list(range(6))
        for group, image in zip(by_type, new_positions):
            for i, j in zip(group, image):
                permutation[i] = j
        if permutation != list(range(6)):
            result.append(tuple(mask_of(permutation[j] for j in vertices(m)) for m in range(64)))
    return tuple(result)


def root_cuts(profile, stats):
    x,z,types,sigma,excess,slack = PROFILES[profile]
    positives = OTHER[:len(types)]
    chosen = (*X[1:1+x],*V[:z],*positives)
    c = mask_of(v for v,k in zip(positives,types) if k=='C')
    q = mask_of(v for v,k in zip(positives,types) if k=='Q')
    good = mask_of(v for v,k in zip(positives,types) if k in 'AC')
    mask = mask_of(chosen)
    support = Support(mask,(mask&(X_MASK|V_MASK))|good,c,q,slack)
    needs = (2,)*x+(1,)*z+tuple(TYPE_DEGREE[k] for k in types)
    column_groups = ((0,),X[x+1:],V[z:],OTHER[len(types):])
    columns = sum(column_groups, ())
    row_maps = make_row_maps('X'*x+'V'*z+types)
    options = tuple(tuple(mask_of(c) for c in combinations(range(6), count)) for count in range(4))

    for outside_x, outside_v, outside_other in product(
            combinations_with_replacement(range(3), len(column_groups[1])),
            combinations_with_replacement(range(2), len(column_groups[2])),
            combinations_with_replacement(range(4), len(column_groups[3]))):
        crossing = (2,*outside_x,*outside_v,*outside_other)
        if sum(max(0, 2-d) for d in crossing) != sigma or sum(max(0, d-2) for d in crossing) != excess:
            continue
        blocks = []
        pos = 0
        for indices in column_groups:
            for i in range(len(indices)):
                index = pos+i
                if i == 0 or crossing[index] != crossing[index-1]:
                    blocks.append([])
                blocks[-1].append(index)
            pos += len(indices)
        earlier = {b: a for block in blocks for a, b in zip(block, block[1:])}
        stats['row_patterns'] += 1

        def search(at, remaining, masks):
            if at == len(columns):
                assert not any(remaining)
                stats['column_normalized'] += 1
                for transform in row_maps:
                    alternate = tuple(x for block in blocks for x in sorted(transform[masks[j]] for j in block))
                    if alternate < masks:
                        return
                stats['cuts'] += 1
                adj = [0]*14
                for v, row in zip(columns, masks):
                    for j in vertices(row):
                        w = chosen[j]
                        adj[v] |= 1 << w
                        adj[w] |= 1 << v
                yield adj, support, columns
                return
            minimum = masks[earlier[at]] if at in earlier else 0
            possible = mask_of(i for i, n in enumerate(remaining) if n)
            for mask in options[crossing[at]]:
                if mask < minimum or mask & ~possible:
                    continue
                left = tuple(n - bool(mask & (1 << i)) for i, n in enumerate(remaining))
                if max(left) <= len(columns) - at - 1:
                    yield from search(at+1, left, masks + (mask,))

        assert sum(needs) == sum(crossing)
        yield from search(0, needs, ())


def completions(adj, outside):
    remaining = [2-adj[v].bit_count() if v in X else 1-adj[v].bit_count() if v in V else -1 for v in H]
    edges = tuple((u, v) for u, v in combinations(outside, 2) if remaining[u] and remaining[v])

    def add(at):
        if at == len(edges):
            if all(remaining[v] == 0 for v in (*X,*V)):
                yield adj
            return
        u, v = edges[at]
        neighbors_left = edges[at+1:]
        # The exclusion branch is impossible if this is the last edge of a
        # still-unsaturated fixed-degree vertex.
        if all(remaining[w] <= 0 or any(w in pair for pair in neighbors_left) for w in (u, v)):
            yield from add(at+1)
        if remaining[u] and remaining[v] and not (adj[u] & adj[v]):
            adj[u] |= 1 << v
            adj[v] |= 1 << u
            for w in (u, v):
                if remaining[w] > 0:
                    remaining[w] -= 1
            yield from add(at+1)
            for w in (u, v):
                if remaining[w] >= 0:
                    remaining[w] += 1
            adj[u] ^= 1 << v
            adj[v] ^= 1 << u

    yield from add(0)


def terminal_options(adj, degrees, mark, maximum_x, *, index=None, coarse=None):
    if index is None:
        index, coarse = INDEX, COARSE
    old = adj[mark]
    blocked = old | (1 << mark)
    for v in vertices(old):
        blocked |= adj[v]
    extras = tuple(vertices(ALL ^ blocked))
    for four in combinations(extras, 4):
        extra = mask_of(four)
        if any(adj[v] & extra for v in four):
            continue
        chosen = old | extra
        x = (chosen & X_MASK).bit_count()
        if x > maximum_x:
            continue
        z = (chosen & V_MASK).bit_count()
        others = tuple(vertices(chosen & ~(X_MASK|V_MASK)))
        kinds = tuple(sorted(degrees[v] for v in others))
        if (x,z,kinds) not in coarse:
            continue
        crossed = tuple((adj[v] & chosen).bit_count() for v in vertices(ALL ^ chosen ^ (1 << mark)))
        sigma = sum(max(0,2-d) for d in crossed)
        excess = sum(max(0,d-2) for d in crossed)
        for profile in index.get((x,z,kinds,sigma,excess),()):
            ambiguous = tuple(v for v in others if degrees[v]==5)
            equal_grade = mask_of(v for v in others if degrees[v]==3)
            for c_set in combinations(ambiguous,profile.types.count('C')):
                c = mask_of(c_set)
                q = mask_of(ambiguous)^c
                yield Support(chosen,(chosen&(X_MASK|V_MASK))|equal_grade|c,c,q,profile.slack)


def compatible(i, first, j, second):
    if first.c & second.q or first.q & second.c:
        return False
    common = (first.good & second.good).bit_count()
    return (not (first.mask & (1<<j)) or common<=2+first.slack) and (
            not (second.mask & (1<<i)) or common<=2+second.slack)


def compatible_supports(domains, *, admissible=None):
    marks = range(len(domains))

    def search(current):
        current = list(current)
        changed = True
        while changed:
            changed = False
            for i, j in permutations(marks, 2):
                old = current[i]
                new = tuple(s for s in old if any(compatible(i,s,j,t) for t in current[j]))
                if not new:
                    return
                if len(new) < len(old):
                    current[i] = new
                    changed = True
        if admissible is not None and not admissible(current):
            return
        branching = [i for i in marks if len(current[i]) > 1]
        if not branching:
            yield tuple(choices[0] for choices in current)
            return
        mark = min(branching, key=lambda v: len(current[v]))
        for choice in current[mark]:
            narrowed = tuple((choice,) if i == mark else current[i] for i in marks)
            yield from search(narrowed)

    yield from search(tuple(domains))


def discarded_pairing(adj, supports):
    good = X_MASK|V_MASK
    for support in supports:
        good |= support.good

    observed = tuple(tuple((1<<v,(adj[v]&support.mask).bit_count()) for v in
                           vertices(ALL ^ support.mask ^ (1<<mark)))
                     for mark,support in enumerate(supports))

    @lru_cache(maxsize=None)
    def permitted(low):
        return (low.bit_count() <= 5
                and all((low&support.mask).bit_count()<=2+support.slack for support in supports)
                and all(not (adj[v] & low) for v in vertices(low)))

    @lru_cache(maxsize=None)
    def forced_drop(marks, low):
        missing = low & X_MASK & ~marks
        return mask_of(mark for mark in vertices(missing) if low&supports[mark].mask or
                       sum(bool(low&bit) for bit,d in observed[mark] if d>=2)>supports[mark].slack)

    def conflicting_parts(parts):
        for mark,support in enumerate(supports):
            overfull = {i for i,(_,low,_) in enumerate(parts) if (low&support.mask).bit_count()>2}
            excess = len(overfull)
            for bit,degree in observed[mark]:
                attachments = set(i for i,(marks,low,_) in enumerate(parts)
                                  if not (marks&(1<<mark)) and low&(1<<mark) and low&bit)
                extra = max(0,degree+len(attachments)-2)-max(0,degree-2)
                if extra:
                    overfull.update(attachments)
                    excess += extra
            if excess>support.slack:
                return overfull
        return set()
    choices = []
    for mark, support in enumerate(supports):
        entrants = support.mask & ~adj[mark]
        entering = tuple(vertices(entrants))
        assert len(entering)==4 and not (adj[mark]&~support.mask)
        alternatives = []
        for first in combinations(entering,2):
            first_pair = mask_of(first)
            second_pair = entrants ^ first_pair
            old = 1 << mark
            first_low = old | (first_pair & good)
            second_low = old | (second_pair & good)
            if permitted(first_low) and permitted(second_low):
                alternatives.append(((old,first_low,0),(old,second_low,first_pair)))
        if not alternatives:
            return False
        choices.append(alternatives)

    @lru_cache(maxsize=None)
    def join(parts):
        for at,(marks,low,_) in enumerate(parts):
            need = forced_drop(marks, low)
            if need:
                one = need & -need
                candidates = ((at,other) for other,(more,_,_) in enumerate(parts) if more&one)
                break
        else:
            conflicting = conflicting_parts(parts)
            if not conflicting:
                return True
            candidates = ((i,j) for i,j in combinations(range(len(parts)),2) if i in conflicting or j in conflicting)
        for at,other in candidates:
            marks,low,forbidden = parts[at]
            more,neighbors,no_neighbors = parts[other]
            merged = low|neighbors
            forbidden_total = forbidden|no_neighbors
            if not (marks&more or merged&forbidden_total) and permitted(merged):
                keep = [part for i, part in enumerate(parts) if i not in (at, other)]
                keep.append((marks|more,merged,forbidden_total))
                if join(tuple(sorted(keep))):
                    return True
        return False

    return any(join(tuple(part for pair in pairing for part in pair)) for pairing in product(*choices))


def run(profile, trace):
    stats = Counter()
    root_width = PROFILES[profile].x
    # The four-X root uses the established exclusion of broad, deficit-four, and P choices.
    index, coarse = (INDEX, COARSE) if profile in BROAD else (NARROW_INDEX, NARROW_COARSE)
    for partial, root, outside in root_cuts(profile, stats):
        for adj in completions(partial, outside):
            stats['graphs'] += 1
            if trace and stats['graphs']%50000==0:
                print(json.dumps(dict(profile=profile,**stats)),flush=True)
            degrees = [row.bit_count() for row in adj]
            choices = [(root,)]
            for mark in X[1:]:
                maximum_x = min(6,9-root_width+root.slack) if root.mask&(1<<mark) else 6
                options = tuple(s for s in terminal_options(adj, degrees, mark, maximum_x=maximum_x,
                                                            index=index, coarse=coarse)
                                if compatible(0,root,mark,s))
                if not options:
                    stats['terminal'] += 1
                    break
                choices.append(options)
            else:
                count = 0
                for supports in compatible_supports(choices):
                    count += 1
                    if discarded_pairing(adj, supports):
                        raise ValueError(f'Compatible low grouping at {profile}: {adj}, {supports}')
                stats['high_assignments'] += count
                stats['witness_cut' if count else 'overlap'] += 1
    actual = tuple(stats[key] for key in COUNTS)
    if actual != EXPECTED[profile]:
        raise ValueError(f'Unexpected counts at {profile}: {dict(stats)}')
    print(json.dumps(dict(profile=profile, **stats, survivors=0)), flush=True)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('profile', nargs='?', choices=TESTED_ROOTS)
    parser.add_argument('--trace', action='store_true')
    args = parser.parse_args()
    for profile in (args.profile,) if args.profile else TESTED_ROOTS:
        run(profile,args.trace)
