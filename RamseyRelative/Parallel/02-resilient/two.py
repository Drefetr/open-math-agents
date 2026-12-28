"""Finite controls for Two.md. Python 3.10+, no solver, run with -B."""

from itertools import combinations, combinations_with_replacement, product

E, O = 0, 1
ROUNDS = 101
RESIDUES = 100
R = 60 * ROUNDS * RESIDUES
GAP = None


def switches(word):
    return sum(x != word[i-1] for i, x in enumerate(word))


def cycle_formula():
    # Brute recurrence over allowed subsets, independent of the gap proof.
    tests = 0
    for n in range(4, 17, 2):
        best = [0] * (1 << n)
        for allowed in range(1 << n):
            if allowed:
                low = allowed & -allowed
                j = low.bit_length() - 1
                nbr = (1 << ((j-1) % n)) | (1 << ((j+1) % n))
                best[allowed] = max(best[allowed-low],
                                    1 + best[(allowed-low) & ~nbr])
            word = [i % 2 for i in range(n) if not (allowed >> i & 1)]
            assert 2*best[allowed] == n - switches(word)
            tests += 1
    print("Cycle formula, forbidden subsets", tests)


def pattern(j, kind, t):
    # Cells strictly before the indicated cut have the first parity.
    initial, cut = (O, 8) if kind == 0 else (E, 5)
    result = []
    for i in range(60):
        a, c = divmod((i - 6*j) % 60, 6)
        if a == 0:
            result.append(GAP)
        else:
            result.append(initial if (a, c) < (cut, t) else 1-initial)
    return result


def signatures():
    patterns = [pattern(j, kind, t) for j, kind, t in
                product(range(10), range(2), range(1, 6))]
    assert len(patterns) == RESIDUES
    # Actual neighbours for each of the 100 inner decoys. Distinct
    # residues imply disjointness even across different five-cycles.
    for idx, sig in enumerate(patterns):
        nbr = [2*((cell*ROUNDS+k)*RESIDUES+idx) + bit
               for cell, bit in enumerate(sig) if bit is not GAP
               for k in range(ROUNDS)]
        assert all((x//2) % RESIDUES == idx for x in nbr)
        assert all((x-nbr[i-1]) % (2*R) >= 2 for i, x in enumerate(nbr))
        assert switches([x % 2 for x in nbr]) == 2
    checks = 0
    for x, y in combinations(patterns, 2):
        assert any(a is not GAP and b is not GAP and a != b
                   for a, b in zip(x, y))
        checks += 1
    assert 2*ROUNDS >= 2*(len(patterns)+1)
    for parity in (E, O):
        contacts = [2*(i*R//4) + (parity ^ (i % 2)) for i in range(4)]
        assert switches([x % 2 for x in contacts]) == 4
        assert all((x-contacts[i-1]) % (2*R) > 1
                   for i, x in enumerate(contacts))
    print("Cycle rank, decoys, distinct pairs", R, len(patterns), checks)

    # The even deletion is anywhere in the empty sector. In another
    # sector the odd deletion has the same parity as every prescribed
    # neighbour there. In the same sector only their order matters.
    choices = 0
    for j in range(10):
        for delta in range(10):
            for even_first in ([True, False] if not delta else [True]):
                kind = int(delta >= 8 or (delta == 0 and not even_first))
                for t in range(1, 6):
                    sig = pattern(j, kind, t)
                    word = []
                    for offset in range(10):
                        sector = (j+offset) % 10
                        bits = sig[6*sector:6*sector+6]
                        if offset == 0:
                            assert bits == [GAP]*6
                            if delta:
                                word.append(E)
                            else:
                                word.extend([E, O] if even_first else [O, E])
                        else:
                            assert GAP not in bits
                            if offset == delta:
                                assert bits == [O]*6
                                word.append(O)
                            word.extend(bits)
                    assert switches(word) == 2
                    choices += 1
    print("Opposite-parity erasure patterns including all five choices", choices)


def block_counts():
    for slots, labels in [(3, 3), (128, 160)]:
        u = slots*25
        pairs = 2*(u*(u-1)//2 - u) + slots*25**2 + labels*50
        print("Slots, labels, penalty cycles, block rank",
              slots, labels, pairs, slots+R*pairs)
    # Extremal local count on three slots with two representatives of
    # each (slot,pool) type. Selected decoys here are mutually nonadjacent.
    labels = list(product(range(3), range(2), range(2)))
    trials = 0
    for mask in range(1 << len(labels)):
        chosen = [x for i, x in enumerate(labels) if mask >> i & 1]
        conflicts = sum(a[0] == b[0] or a[1] == b[1]
                        for a, b in combinations(chosen, 2))
        for occupied in range(8):
            vacant = 3 - occupied.bit_count()
            blocked = sum(occupied >> a[0] & 1 for a in chosen)
            assert len(chosen) - conflicts - blocked <= min(2, vacant)
            trials += 1
    print("Reduced block loss tests", trials)

    # A released anchor label either marks a slot (or no slot)
    # and blacklists at most two outer decoys, or does neither.
    # The maximal blacklist has four labels, in at most four cycles.
    for bad in combinations_with_replacement(range(5), 4):
        assert set(range(5)) - set(bad)
    for selected in range(1 << 5):
        if all(selected >> i & 1 for i in range(5)):
            assert not any(all(c[i-1] != c[i] for i in range(5))
                           for c in product(range(2), repeat=5))
        else:
            assert any(not (selected >> i & 1) for i in range(5))


def paths(length):
    q = range(3*length)
    edges = {(i, i+1) for i in q if (i+1) % length}
    pairs = [p for p in combinations(q, 2) if p not in edges]
    # For a given exposed parity, one of the two triggers selects
    # the opposite parity in a full cycle and is unaffected.
    paid = [p[b ^ 1] for p in pairs for b in (E, O)]
    assert set(paid) == set(q)
    a = length//2
    groups = [{j*length+x for j in range(3)
               for x in (2*i, 2*((i+1) % a)+1)} for i in range(a)]
    assert set.union(*groups) == set(q) and sum(map(len, groups)) == len(q)
    for i, group in enumerate(groups):
        assert not group & groups[i-1]
        assert not any(set(e) <= group for e in edges)
        for j in range(3):
            x, y = sorted(x for x in group if x//length == j)
            assert (y-x) % 2 and y-x >= 3
            assert all((v, v+1) in edges for v in range(x, y))
    cases = 0
    for k in range(3):
        for marks in combinations_with_replacement(paid, k):
            omissions = set(marks)
            assert len(omissions) <= k
            assert set(range(3)) - {v//length for v in omissions}
            cases += 1
    print("Path length, cycles, release multisets", length, len(pairs), cases)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    cycle_formula()
    signatures()
    block_counts()
    for length in (6, 8, 10):
        paths(length)
