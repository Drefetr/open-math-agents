"""Finite controls for BankCompletion. No enumeration of host graphs."""
from itertools import product

from exchange_prices import triangles
from protected_payment import host, safe, subsets


def free_swaps():
    owners = set("sp")
    bank = set("tuvw")
    for collision in (False, True):
        edges = triangles("stu", "pvw")
        if collision:
            edges |= triangles("sup")
        bad = host(edges)
        assert safe(bad, owners) and safe(bad, bank)
        for t, v in product("tu", "vw"):
            centre = {"s": t, "p": v}
            for group in subsets(owners):
                out = (bank - {centre[x] for x in group}) | group
                assert len(out) == len(bank)
                assert safe(bad, out) == (not collision or group != owners or t == "u")


def synchronize():
    # Rows of a link. Each early centre chooses one end of every edge.
    edges = [("a", "b"), ("c", "d"), ("e", "f")]
    for m in (3, 8, 31):
        mask = (1 << m) - 1
        pattern = mask // 3
        vec = {"a": pattern, "c": pattern ^ mask, "e": pattern ^ 1}
        for x, y in edges:
            vec[y] = vec[x] ^ mask
        assert len(set(vec.values())) > 2
        # Later centre p reaches the first two edges, not the third.
        vec["p"] = pattern
        assert all(vec[x] ^ vec[y] == mask
                   for x, y in edges + [("p", "b"), ("p", "c")])
        hit = {"b", "c"}
        assert not any((vec[x] ^ vec["p"]) == mask for x in "ef")
        remaining = [(x, y) for x, y in edges if hit.intersection((x, y))]
        assert len(remaining) == 2
        assert {vec[x] for pair in remaining for x in pair} == {pattern, pattern ^ mask}
        assert max(pattern.bit_count(), (pattern ^ mask).bit_count()) >= (m + 1)//2


def reservations():
    # Incomplete lists can use points. Retaining them in Z gives a joint cover.
    links = [[(0, 1), (2, 3)], [(0, 2), (4, 5)], [(4, 6), (5, 7)],
             [(6, 8), (7, 9)]]
    used, failed = set(), []
    for i, link in enumerate(links):
        chosen = []
        for pair in link:
            if not used.intersection(pair):
                chosen.append(pair)
                used.update(pair)
            if len(chosen) == 2:
                break
        if len(chosen) < 2:
            failed.append(i)
    assert failed == [1, 2]
    assert all(used.intersection(pair) for i in failed for pair in links[i])
    assert len(used) <= 4 * len(links)


if __name__ == "__main__":
    free_swaps()
    synchronize()
    reservations()
    print("OK: flexible swaps, two-owner collision, common shores, incomplete reservations")
