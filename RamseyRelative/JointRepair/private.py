"""Verify the fifteen-site replacement of Private.md by two exact counts.

Run python3 -B private.py. No solver, file input or external package is used.
"""

from functools import lru_cache
from itertools import combinations

NEIGHBOURS = (
    23058, 9505, 6472, 18052, 8641, 706, 17460, 2104,
    16406, 8233, 4170, 8325, 1029, 2578, 329,
)
GROUPS = (194, 48, 3840, 28672)  # A, B, H, Q
VERTICES = range(15)
ALL = (1 << len(VERTICES)) - 1


def require(condition, message):
    if not condition:
        raise ValueError(message)


def vertices(mask):
    return [i for i in VERTICES if mask & (1 << i)]


def check_graph():
    require(len(NEIGHBOURS) == len(VERTICES), "wrong number of rows")
    for i, row in enumerate(NEIGHBOURS):
        require(0 <= row <= ALL and not row & (1 << i), f"bad row {i}")
    edges = []
    for i, j in combinations(VERTICES, 2):
        ij = (NEIGHBOURS[i] >> j) & 1
        ji = (NEIGHBOURS[j] >> i) & 1
        require(ij == ji, f"asymmetric pair {i},{j}")
        if ij:
            edges.append((i, j))
            require(not NEIGHBOURS[i] & NEIGHBOURS[j], f"triangle at {i},{j}")
    seen = 0
    for group in GROUPS:
        require(0 < group <= ALL and not seen & group, "overlapping or invalid groups")
        require(all(not NEIGHBOURS[i] & group for i in vertices(group)),
                f"group {group} contains an edge")
        seen |= group
    return edges


@lru_cache(None)
def independence(mask):
    if not mask:
        return 0
    i = mask.bit_length() - 1
    rest = mask ^ (1 << i)
    return max(independence(rest), 1 + independence(rest & ~NEIGHBOURS[i]))


def restored(hit):
    a, b, h, q = (bool(hit & (1 << i)) for i in range(4))
    if q:
        return 3 if h else 4
    if h:
        return 3 if a and b else 4
    return 6 - a - b


def main():
    edges = check_graph()
    edge_masks = [(1 << i) | (1 << j) for i, j in edges]
    independent = [
        mask for mask in range(ALL + 1)
        if all(mask & edge != edge for edge in edge_masks)
    ]
    profile = []
    for hit in range(16):
        deleted = 0
        for i, group in enumerate(GROUPS):
            if hit & (1 << i):
                deleted |= group
        cap = max(mask.bit_count() for mask in independent if not mask & deleted)
        require(independence(ALL ^ deleted) == cap, f"counts disagree at {hit}")
        require(cap <= restored(hit), f"restoration fails at {hit}")
        profile.append(cap)
    require(profile[:8] == [6, 5, 5, 4, 4, 4, 4, 3], "first eight entries")
    require(profile[8] == 4 and profile[12] == 3, "Q and HQ entries")
    print("vertices", len(VERTICES), "edges", len(edges), "independent", len(independent))
    print("groups", [vertices(g) for g in GROUPS])
    print("profile", *profile)
    print("restored", *(restored(hit) for hit in range(16)))


if __name__ == "__main__":
    main()
