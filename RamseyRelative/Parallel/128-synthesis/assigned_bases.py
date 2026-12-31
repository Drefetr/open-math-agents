"""Local exact checks for AssignedBases.md, without first-failure assumptions."""
from fractions import Fraction as F
from itertools import product
from cut_rewiring import edge, conflicts, powers


def assignments():
    # Four labels and four possible boards. One possible contact per
    # label/board, shared between the two labels of each batch.
    labels = set(range(4))
    boards = [set(range(4+6*j, 10+6*j)) for j in range(4)]
    batches = [{0, 1}, {2, 3}]
    for rows in product(range(16), repeat=2):
        contacts = {i: {min(t) for j, t in enumerate(boards)
                        if rows[i % 2] & (1 << j)} for i in labels}
        w = {i: F(len(contacts[i]), 4) for i in labels}
        used, selected, reserved = set(), set(), set()
        witnesses = []
        for batch in batches:
            neighbors = set.union(*(contacts[i] for i in batch))
            bound = 2*sum(w[i] for i in batch)
            cheap = [j for j, t in enumerate(boards) if len(t & neighbors) <= bound]
            assert len(cheap) >= 2
            j = next(j for j in cheap if j not in used)
            used.add(j)
            u = boards[j]-neighbors
            assert not (u | batch) & selected
            selected.update(u | batch)
            witnesses.append(u | batch)
            # Full bare blockers and mixed bare witnesses. The internal
            # point of label i sees only i and its designated board points.
            for i in batch:
                start = 30+i
                terminal = min(boards[j])+1+i
                assert terminal in u
                assert not {start, terminal} & reserved
                reserved.update({start, terminal})
            for x in powers(batch):
                assert all(not contacts[i] & u for i in x)
                assert (u | x) & labels == x
                for h in range(1, 10):
                    d, cap = 4, 10
                    if (h+1)*len(x) > d+bound:
                        assert len(u)+(h+1)*len(x) > cap
        g = {edge(i, t) for i in labels for t in contacts[i]}
        g.update(edge(i, 30+i) for i in labels)
        g.update(edge(30+i, min(t)+1+i) for t in boards for i in labels)
        # The graph is bipartite (move the designated terminal points
        # onto the label shore), so every edge in g is bare.
        shore = labels | {min(t)+1+i for t in boards for i in labels}
        assert all(len(e & shore) == 1 for e in g)
        assert all(not any(e <= w for e in g) for w in witnesses)
        for w in witnesses:
            for i in labels & w:
                assert edge(i, 30+i) in g
                assert any(edge(30+i, y) in g for y in w & reserved)
    # A triangle becomes bare after a veto. Its two endpoints then
    # cannot serve as a batch in the intrinsic remainder.
    v = {0, 1, 2}
    g = {edge(0, 1), edge(0, 2), edge(1, 2)}
    assert edge(0, 1) not in conflicts(v, g)
    assert edge(0, 1) in conflicts({0, 1}, {edge(0, 1)})


def hard_step(weights, edges, root, cap, r):
    # The hard-only step has half the mass on the remainder.
    z = sum(weights)
    p = max(F(1, r), min(F(1), F(z, cap*root)))
    if p == 1:
        return "saturated"
    left = set(range(len(weights)))
    classes = []
    while True:
        neighborhoods = [{y for y in left if edge(x, y) in edges} for x in left]
        part = next((a for a in neighborhoods if
                     sum(weights[i] for i in a)*root**2 > z), None)
        if part is None:
            break
        assert not any(e <= part for e in edges)
        classes.append(part)
        left -= part
    assert len(classes) <= root**2
    mass = [(p/(2*root**2), a) for a in classes]+[(p/2, left)]
    means = [F(0)]*len(weights)
    expected = F(0)
    for prob, group in mass:
        new = [w/prob if i in group else 0 for i, w in enumerate(weights)]
        for i, w in enumerate(new):
            means[i] += prob*w
        expected += prob*sum(2*new[i]*new[j] for i, j in edges)
    assert means == list(weights)
    assert expected <= F(2*cap*z, root)
    return "peel" if classes else "remainder"


def lower():
    cycle = {edge(i, (i+1) % 5) for i in range(5)}
    cases = {hard_step(w, cycle, root, 5, 4)
             for root in (1, 2, 3) for w in product((0, 1, 3), repeat=5)}
    assert cases == {"peel", "saturated", "remainder"}
    # The Cauchy lower bound allows correlation with the random cap.
    for a, b in product(range(1, 6), repeat=2):
        assert (F(9, a)+F(49, b))*(a+b) >= 100


if __name__ == "__main__":
    assignments()
    lower()
    print("Assignments, subcollections, disjoint resources and hard steps passed.")
