"""Positive terminal-graph controls. Run with python3 -B check.py."""
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O or PYTHONOPTIMIZE")


def bits(mask):
    while mask:
        v = (mask & -mask).bit_length() - 1
        yield v
        mask ^= 1 << v


def ranks(graph, tests):
    """Compute a finite rank table, then check its partition identities."""
    table = {0: (0, None)}

    def visit(mask):
        if mask not in table:
            # Remove private points first. Break the dense class join
            # at a high-degree point, then peel short paths from the ends.
            private = mask & ((1 << 20) - 1)
            if private:
                v = next(bits(private))
            else:
                degree = {x: (graph[x] & mask).bit_count() for x in bits(mask)}
                v = max(degree, key=degree.get)
                if degree[v] <= 2:
                    v = min(degree, key=degree.get)
            rest = mask ^ (1 << v)
            value = max(visit(rest), 1 + visit(rest & ~graph[v]))
            table[mask] = (value, v)
        return table[mask][0]

    values = [visit(mask) for mask in tests]
    # The check needs no assumption on how the pivot was chosen.
    for mask, (value, v) in table.items():
        if not mask:
            assert value == 0
            continue
        assert mask >> v & 1
        skip = mask & ~(1 << v)
        take = skip & ~graph[v]
        assert value == max(table[skip][0], 1 + table[take][0])
    return values, len(table)


def control(g, mode):
    # Y_i = K_{2,2} + K_{3,3}. Each has ten points, rank five.
    # Targets 0..19 paired consecutively, 20,21 without core contacts.
    # The free labels start at 22.
    m = 22 + g
    cap = m + 5
    old = 42 + 2 * m
    graph = [0] * (old + g + 1)
    first = {0, 1, 4, 5, 6}
    second = set(range(10)) - first

    def y(i, s):
        return 10 * i + s

    def z(t):
        return 20 + t

    def u(i, t):
        return 42 + i * m + t

    def edge(v, w, add=True):
        assert v != w and bool(graph[v] >> w & 1) != add
        graph[v] ^= 1 << w
        graph[w] ^= 1 << v

    def assigned(i, s):
        if mode == "predecessor" and s == 9 - 2 * i:
            return {0, 1, 7, 8, 9}
        return first if s in first else second

    for i in range(2):
        for a, b in [(range(2), range(2, 4)), (range(4, 7), range(7, 10))]:
            for v, w in product(a, b):
                edge(y(i, v), y(i, w))
        for t in range(m):
            if t < 22:
                edge(u(i, t), z(t))
            j = 1 - i
            default = first if j == 0 or mode == "default" else second
            for v in assigned(j, t // 2) if t < 20 else default:
                edge(u(i, t), y(j, v))
    for s in range(10):
        edge(z(2 * s), z(2 * s + 1))
    for a, b in product(range(m), repeat=2):
        if a != b:
            edge(u(0, a), u(1, b))
    for h in range(g):
        for i in range(2):
            edge(old + h, u(i, 22 + h))

    extra = old + g
    if mode == "enlarge":
        edge(u(0, 0), u(1, 22), False)
        edge(u(0, 22), u(1, 1), False)
        for v in [u(0, 0), z(1)]:
            edge(old, v)
        for v in [u(0, 22), u(1, 22), u(1, 1), z(0)]:
            edge(extra, v)
    else:
        p = {"three": 20, "free": 22, "default": 0, "predecessor": 0}[mode]
        for i in range(2):
            edge(u(i, p), u(1 - i, p + 1), False)
            edge(extra, u(i, p))
            edge(extra, u(i, p + 1))
        if mode == "free":
            edge(old, old + 1)
        elif mode == "default":
            edge(extra, z(20))
        elif mode == "predecessor":
            for i in range(2):
                edge(extra, y(i, 9 - 2 * i))
        else:
            edge(z(20), z(21))

    for v, adj in enumerate(graph):
        assert all(not (graph[w] & adj) for w in bits(adj))
    masks, tests = [], []
    for mask in range(1 << (g + 1)):
        selected = mask << old
        if any(graph[v] & selected for v in bits(selected)):
            continue
        remaining = (1 << old) - 1
        for v in bits(selected):
            remaining &= ~graph[v]
        masks.append(mask)
        tests.append(remaining)
    values, states = ranks(graph, tests)
    assert values[0] == cap
    assert all(x + a.bit_count() <= cap for a, x in zip(masks, values))
    print(mode, "g", g, "cap", cap, "states", states, "mask/rank",
          " ".join(f"{a}/{x}" for a, x in zip(masks, values)))


if __name__ == "__main__":
    for params in [(2, "predecessor"), (2, "default"), (1, "enlarge"),
                   (2, "enlarge"), (2, "free"), (0, "three")]:
        control(*params)
