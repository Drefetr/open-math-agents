"""Local checks for JointTips.md. No assumption of Ramsey extremality."""
from itertools import combinations, product
from cut_rewiring import conflicts, edge, powers


def check_groups():
    # Each tip has a common star and a disjoint matching. An extra candidate
    # loses its matching to the first reservation, but can join the extension.
    centres = (0, 1)
    stars = ({2, 3, 4, 5}, {6, 7, 8, 9})
    s = set(range(26))
    groups = [(26, 27), (28, 29)]
    o = set(range(26, 31))
    links = {}
    for i, group in enumerate(groups):
        for x in group:
            j = 10+4*(x-26)
            links[x] = {edge(i, v) for v in stars[i]} | {edge(j, j+1), edge(j+2, j+3)}
    links[30] = {edge(0, 2), edge(10, 11), edge(14, 15)}
    graph = set().union(*links.values())
    for x in o:
        graph.update(edge(v, x) for v in set().union(*links[x]))
    bad = conflicts(s | o, graph)
    assert bad == {e | {x} for x in o for e in links[x]}
    # The fifth tip can see other edges if the base is changed. Always
    # check actual triangles before testing the recorded links.
    q, selected = set(), set()
    vetoes = []
    for i, group in enumerate(groups):
        live = {x: [e for e in links[x] if not e & q] for x in o}
        veto = {x for x in o if not any(len(set().union(*m)) == 6
                                        for m in combinations(live[x], 3))}
        vetoes.append(veto)
        assert not veto.intersection(group)
        q.add(i)
        for x in group:
            extra = [e for e in live[x] if not e & q]
            assert len(extra) == 2
            q.update(*extra)
            leaves = sorted(stars[i]-q)[:2]
            assert len(leaves) == 2
            q.update(leaves)
            selected.add(x)
    assert 30 not in vetoes[0] and 30 in vetoes[1]
    u = o-selected
    assert u == {30} and not any(e <= u | selected for e in bad)
    # Test every occupied subset. Compute minimum cover exactly using
    # isolated matching edges and the two disjoint stars.
    for subset in powers(selected):
        occupied = {i for i, group in enumerate(groups) if subset.intersection(group)}
        es = set().union(*(links[x] for x in subset))
        for surviving in powers(centres):
            needed = occupied-surviving
            residual = [e for e in es if not e & needed]
            mandatory = set().union(*(e-surviving for e in residual if e & surviving))
            matching = [e for e in residual if not e & surviving]
            assert len(set().union(*matching)) == 2*len(matching)
            assert not any(e & mandatory for e in matching)
            cost = len(needed)+len(mandatory)+len(matching)
            extra = sum(2*len(subset.intersection(groups[i])) for i in occupied & surviving)
            assert cost >= 2*len(subset)+len(needed)+extra
    # A distinct edge for each of the five tips certifies the exact cap.
    assert any(len(set().union(*choice)) == 2*len(o)
               for choice in product(*links.values()))


def check_rainbow():
    # Test the matching and trimming proof on an adversarial family where
    # some additional edges spend reserved leaves of other groups.
    tips = set(range(32))
    centres = {i//8 for i in tips}
    leaves = {i: set(range(4+16*i, 4+16*(i+1))) for i in tips}
    for offset in range(32):
        used = set(centres)
        chosen = set()
        for i in sorted(tips):
            if i % 8 == 0:
                continue
            # Private disjoint edges can all hit the same leaf lists.
            j = 4+2*((i+offset) % 32)
            e = {j, j+1}
            assert not used & e
            used.update(e)
            chosen.add(i)
        good = {i for i in chosen if len(leaves[i]-used) >= 8}
        assert 3*len(chosen) >= len(tips)-len(centres)
        assert 32*len(good) >= 7*len(tips)
        assert 16*len({i//8 for i in good}) >= len(centres)


if __name__ == '__main__':
    check_groups()
    check_rainbow()
    print("Changing vetoes, common extension, subset prices and 32 trimming tests passed")
