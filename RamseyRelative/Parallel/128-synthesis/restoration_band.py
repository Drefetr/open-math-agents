"""Small controls for the finite restoration argument, with frozen H conflicts."""
from itertools import combinations
from cut_rewiring import edge, powers, safe


def check(triangle):
    left, right = set(range(6)), set(range(6, 10))
    vertices = left | right | {10}
    edges = {edge(x, y) for x in left for y in right}
    if triangle:
        vertices |= {11, 12}
        edges |= {edge(a, b) for a, b in combinations([10, 11, 12], 2)}
    z = left | {10}
    b, j, scale = 2, 2, 2
    choices = safe(vertices, edges)
    cap = max(map(len, choices))
    assert all(len(left-u) <= cap-len(u) for u in choices if cap-len(u) < b)
    # Test the precise consequence of the order hypothesis on this control.
    off = safe(vertices-z, {e for e in edges if not e & z})
    assert max(map(len, off)) > cap-b-j
    if triangle:
        assert {11, 12} in choices and {11, 12} not in off
    domain = [u for u in choices if len(u & z) <= scale*j]
    base = min(domain, key=lambda u: scale*(cap-len(u))+len(u & z))
    t = len(base & z)
    a = cap-len(base)
    assert t == int(not triangle)
    assert b <= a < b+j and t <= scale*(b+j-1-a)
    assert not any(base < u for u in choices)
    for extra in powers(z-base):
        if len(extra) < scale:
            assert max(len(u) for u in choices if u & z <= (base & z) | extra) == len(base)
    for u in choices:
        gain = len(u)-len(base)
        delta = len(u & z)-t
        if u in domain:
            assert scale*gain <= delta
        if gain > 0:
            assert delta >= scale*min(gain, a-b+1)
        c, w = len(base-z-u), len(u-z-base)
        assert c-w >= (scale-1)*min(gain, a-b+1)
        if scale*(c-w) < (scale-1)*(scale*j-t):
            assert u in domain and (scale-1)*delta <= scale*(c-w)
        if c < scale-1:
            assert gain <= 0


def exchanges():
    # Complete crossing between banks. The second bank has extra alternatives
    # on an edge and a two-leaf star. Generate safe sets bank by bank.
    left, right = set(range(10)), set(range(10, 18))
    local = set(range(18, 23))
    edges = {edge(18, 19), edge(20, 21), edge(20, 22)}
    choices = [a | b for bank in (left, right) for a in powers(bank)
               for b in safe(local, edges)]
    cap = max(map(len, choices))
    assert cap == 13
    assert all(len(left-u) <= cap-len(u) for u in choices if cap-len(u) < 2)
    base = right | {19, 21, 22}
    assert base in choices and 2*(cap-len(base)) == min(
        2*(cap-len(u))+len(u & left) for u in choices if len(u & left) <= 4)
    costs = {18: {19}, 20: {21, 22}}
    for labels in powers(costs):
        removed = set().union(*(costs[x] for x in labels))
        if len(removed) > 2:
            continue
        start = (base-removed) | labels
        extensions = [u for u in choices if start <= u]
        assert extensions
        for u in extensions:
            assert base-u == removed and u & costs.keys() == labels
            assert 2 <= cap-len(u) < 6
            assert len(left-u)-(cap-len(u)) >= 4


if __name__ == "__main__":
    check(False)
    check(True)
    exchanges()
    print("Restoration and exchange controls passed.")
