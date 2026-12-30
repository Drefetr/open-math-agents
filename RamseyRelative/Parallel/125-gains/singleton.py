"""Check the singleton table directly against possible old contacts."""
from itertools import combinations

raw = ("02 03 05 08 0A 0C 12 14 16 19 1A 27 2B 36 39 3D "
       "4C 4D 5D 68 6C 7A 7C 7D 8D BC BD")
edges = {tuple(int(c, 16) for c in pair) for pair in raw.split()}
assert __debug__
assert all(0 <= i < j < 14 for i, j in edges)
for i, j, k in combinations(range(14), 3):
    assert not {(i, j), (i, k), (j, k)} <= edges

# Each atom describes all contacts of one old point to z,d,a,b,c.
atoms = ["z", "d", "a", "b", "c", "ab", "ac", "bc", "abc"]
atom_sites = []
for atom in atoms:
    blocked = set()
    for label, sites in zip("zdabc", [{0, 1}, {2, 3, 4}, {5}, {8, 9}, {10, 11}]):
        if label in atom:
            blocked.update(sites)
    if "a" in atom:
        if "b" not in atom:
            blocked.add(6)
        if "c" not in atom:
            blocked.add(7)
    assert all(not {i, j} <= blocked for i, j in edges)
    atom_sites.append(blocked)

hist = [0] * 15
bad = set()
for mask in range(1 << 14):
    if any((mask >> i) & (mask >> j) & 1 for i, j in edges):
        continue
    sites = {i for i in range(14) if mask >> i & 1}
    hist[len(sites)] += 1
    possible = [a for a, blocked in zip(atoms, atom_sites) if not blocked & sites]
    for sub in range(1 << len(possible)):
        contacts = [a for i, a in enumerate(possible) if sub >> i & 1]
        missed = set("zdabc") - set("".join(contacts))
        restored = max(int("z" in missed), len(missed - {"z"}))
        if len(sites) > 2 + restored:
            bad.add(("".join(format(i, "X") for i in sorted(sites)),
                     "".join(sorted(missed)), "abc" in contacts))
assert bad == {("0467", "dz", True)}
print("independent", hist)
print("exceptions", sorted(bad))
