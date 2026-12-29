"""Check SwitchProof.json from all 8192 masks. No producer imports."""
import json
from pathlib import Path
from collections import Counter

if not __debug__:
    raise RuntimeError("assertions must be enabled")
n = 13
V = range(n)
M = range(1 << n)
def bits(m):
    return (i for i in V if (m >> i) & 1)
def mask(indices):
    return sum(1 << i for i in indices)

# Build the graph using the two forward steps, then symmetrise.
nb = [0] * n
for i in V:
    for d in [1, 5]:
        j = (i+d) % n
        nb[i] |= 1 << j
        nb[j] |= 1 << i

def size(m):
    return m.bit_count()
def edges(m):
    return sum(size(nb[i] & m) for i in bits(m)) // 2

def verify():
    proof = json.loads(Path(__file__).with_name("SwitchProof.json").read_text())
    for i in V:
        assert size(nb[i]) == 4 and edges(nb[i]) == 0
        assert all(nb[i] & nb[j] for j in V if not nb[i] & (1 << j))
    X = mask(range(6, 13, 2))
    Y = mask(range(7, 12, 2))
    gap = mask([0, 5])
    assert not X & Y and edges(X) == edges(Y) == 0
    assert not [j for j in bits((1 << n)-1-X) if not nb[j] & X]
    assert mask(j for j in bits((1 << n)-1-Y) if not nb[j] & Y) == gap
    counts = [edges(m) for m in M]
    independent = [m for m in M if not counts[m]]
    assert max(map(size, independent)) == 4
    tops = {m for m in independent if size(m) == 4}
    assert sorted(proof["tops"]) == sorted(tops)
    assert all(m & (X | Y) for m in tops)
    # Independently check the support counts underlying every guard type.
    for t in tops:
        assert mask(j for j in V if not nb[j] & t) == t
    states = [{t for t in tops if not t & contact} for contact in [Y, X]]
    assert not states[0] & states[1]
    print("masks", len(M), "independent", len(independent), "maxima", len(tops))
    print("pure 0, pure 1, mixed", *map(len, states), len(tops - set.union(*states)))

    domain = [m for m in M if counts[m] <= 1]
    assert [r[0] for r in proof["rows"]] == domain
    cases = Counter()
    refined = 0
    for r, off, on, clean in proof["rows"]:
        for w, possible, avoid in [(off, states[0], 0), (on, states[1], 0),
                                   (clean, states[0], gap)]:
            if w:
                assert w in possible and not w & (r | avoid)
            else:
                assert all(t & (r | avoid) for t in possible)
        assert off or on
        cases[bool(off), bool(on)] += 1
        if not r & X or (not counts[r] and size(r & X) == 1):
            assert off
        if not r & Y or (not counts[r] and size(r & Y) == 1):
            assert on
        if not counts[r] and (not r & X or not on):
            assert clean
            refined += 1
    print("rows", len(domain), "only 0, only 1, both",
          cases[True, False], cases[False, True], cases[True, True])
    print("required 0 avoiding both gaps", refined)

    # One representative in each of the six stated classes.
    a = mask([1, 4, 7, 8, 10, 11])
    used = [(i, j) for i in bits(a) for j in bits(a & nb[i]) if i < j]
    assert used == [(7, 8), (10, 11)]
    assert all(t & a for t in states[0] | states[1])
    assert not any(all(t & r for t in states[0] | states[1]) for r in domain)
    print("two-erasure row", list(bits(a)), "edges", used,
          "pure supports hit", len(states[0] | states[1]))

if __name__ == "__main__":
    verify()
