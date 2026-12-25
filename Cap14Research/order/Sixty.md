# A sixty-edge prescription bound and a shorter order argument

This route strengthens the small prescription step in [Order27.md](Order27.md) in the case needed at a critical star. The original argument with P54 remains a separate check. All graphs are simple, all edge counts here unordered, and the order of a critical graph counts only supported vertices.

## The finite lemma

A K₄-free graph on ten positions has a head assignment as in the nine-position proof or one of the following forms.

* It contains a complete tripartite graph with three classes of size three on nine positions. The edges at the extra position are unrestricted.
* It is the ten-position graph obtained by subdividing one edge of that tripartite graph and joining the new vertex to the opposite class.

[Prescription/Matrix.lean](../../Prescription/Matrix.lean) stores adjacency matrices in 100 bits. For a proposed relabelling, check both compositions of the two vertex maps. Pull the target rows by the forward map and the source columns by its inverse. Bitwise inclusion then checks every required edge.

The certificate concerns **all** spanning subgraphs of each upper matrix. Every branch omits one or more undirected edges, then uses a checked permutation into a strictly earlier matrix.

* On four positions, one of six pairs must be absent. These are the only branches at a four-position test.
* On a head template, colour each edge red if either endpoint points to the other, and blue otherwise. Check every triangle. A missing head edge in the subgraph changes its head to a self-head, which leaves the colour of each surviving edge unchanged. A blue pair with two distinct nontrivial heads requires a cross adjacency. If both cross adjacencies fail, one of the checked branches applies. A common head already supplies a triangle.
* On an exceptional template, either all the edges needed for its form are present or there is a branch for a missing one. For the subdivision the upper mask also verifies all required nonedges.

Starting from the final complete ten-position graph proves coverage by induction. No completeness result for graph generation or canonical labelling enters. The search used progressively larger upper graphs, adding a universal position and branching on four-cliques. A subgraph search reused previously covered matrices. Only the certificate is needed to reproduce the proof. [Check60.py](Check60.py) independently reads the packed Lean literals, checks individual matrix entries and replays the proof in order.

| Rule | Matrices | References |
|---|---:|---:|
| Four positions | 6115 | 36690 |
| Heads | 1247 | 6520 |
| Tripartite | 2 | 54 |
| Subdivision | 1 | 31 |
| Total | 7365 | 43295 |

The original ten-position extension argument uses the head assignment to extend across the blue rows. The tripartite exception would cost at least 65 edges in a failure, by `Failure.triple_base_cost`. The subdivision admits a colouring with up to thirteen prescribed positions, by `Failure.jay_blue`.

Let F be K₄-free and admit an unrestricted good colouring. Let X induce a triangle-free graph on at most nine positions. If no good colouring makes all edges in X blue then F has at least **60** edges. Indeed if F has at most 59, use `Failure.reduce_fixed` to minimise and move positions while keeping at most thirteen prescribed ones. The resulting failure must have at least eleven free positions by the lemma, and is closed. With w free positions, b edges in X and c crossing edges we have

    8w + 2b + c ≤ 118,    b ≥ 4,    c ≥ 2w.

Thus w=11, b=4 and c=22. The existing `Failure.Critical.four_boundary` excludes this case. The free-position count, unrestricted colouring and prescription size are relevant. This argument does not prove the 65-edge estimate.

## Weaker exterior requirements

Suppose a K₄-free minimal failure Q on q≤26 supported vertices occurs as a subgraph of a K₄-free ambient host of safe-set cap 14, with at least 59 exterior vertices. Write w(x)=d(x)−8 and s(x) for the sum of w over the Q-neighbours of x. For the argument below it suffices to prove

    d                 8    9    10   11   higher
    s upper bound    12   12     6    2   impossible.

Use the same W, h, z, clipped count c, private groups and b values as in the exterior argument in [Order27.md](Order27.md). For degrees eight and nine simply use c≥59−z and z≤23,17 respectively. At degree ten, the estimates with p=h+1 suffice through z=11. At z=12,13, use the elementary charge z−2−2h when p=h. It follows by counting at most two nonmeeting vertices and at most two single contacts per private point. This gives at most four, respectively zero, groups of size at least four under budgets 8,0. A group of size five costs at least z−5, so the total b is at most 34,30 respectively, more than sufficient. Degrees eleven and higher need only the p=h+1 charge. No improvement at p=h or p=h−1 is needed.

## Critical stars with the weaker bounds

Write M for the edge count and F=2M−8q for total excess. Reversing the sum of the s values gives 9F+8t+16j≤12q, where t counts tens and j counts elevens. Indeed the weights at tens and elevens contribute two and six extra respectively to the sum of degree times weight above 9F. Their s ceilings improve 12 by six and ten. Thus M≤120 in the presence of any ten or eleven, using parity.

For any root x let H be its link of size d. It is triangle-free, has minimum degree two, and no bipartition with at most one monochromatic edge. Besides Mantel's estimate we have

    16e(H) ≤ (2d−1)².

Choose a maximum-degree position of degree a. Its open neighbourhood A is independent. The complement B must contain an edge yz. Summing degrees over B gives e(H)+e(B)≤a(d−a). Since y and z have disjoint neighbours in A, the cross count is at most a(|B|−1). Add the two bounds and complete the square. In particular the ceilings at ten and eleven are 22 and 27.

For v in H, prescribe blue edges among its neighbours outside H and x, in Q−v. This fails by `Exterior41.failed`, while deleting v gives an unrestricted colouring. The prescribed set is triangle-free and has at most 11−3=8 vertices by the two-common-neighbour property. Choose an edge-minimal failing subgraph K. It has at least 60 edges. Its supported free vertices have degree at least eight, their links do not admit a split with at most one monochromatic edge, and each incident edge has two common neighbours. These facts are `Failure.Critical.eight`, `.strong` and `.two`.

Let Z be the positions of H absent from the support of K. It contains v. Every light position (weight zero) adjacent to an absent position is absent as well, since it is free and cannot lose any neighbour. If x survives then its link in K has at least eight positions. If x is absent then U=H∖Z satisfies

    w(y) ≥ 1 + degree from y into H∖U  for all y in U
    60 + d + sum over Z of (7+w(y)) − e(Z) ≤ M.

Call a subset satisfying the first inequality stable. It consists entirely of heavy positions, and any union of stable sets is stable. The loss inequality just counts the edges at x and Z once.

### Forcing loss of the root

At d=10 or 11 there is some v for which the root is absent. Otherwise every absent set has size at most d−8, so each position sees at most d−9 lights. At ten, adjacent lights are impossible. A neighbour of either outside the pair would force three drops. Thus each of at least four lights sees at least two heavy positions, while at most six heavies see at most one light each.

At eleven there are at most two heavy positions, each seeing at most two lights. Pick a light position with no heavy neighbour. Choosing it forces itself and at least two neighbours to drop. If those three have a heavy neighbour, choosing that heavy forces all four to drop. Otherwise the three are closed under all neighbours, since all their light neighbours are already absent. This contradicts minimum degree two and triangle-freeness.

At eleven, a nonempty stable set costs at least three units of weight, impossible. Losing the entire link costs at least 11+77−27=61, also impossible.

### The union argument at ten

Every loss of x must retain a nonempty stable set. Otherwise M≥60+10+70+s−22=118+s. Hence s≤2, F≥28, t≤7 by 9F+8t≤312, and there are at least eight lights. But F≤q−8+t≤25.

Take R to be the union of all stable sets in H. Its size r lies between one and six. Each position in R has weight one or two and has at most one neighbour outside R. The total number of exits is at most 6−r. We use one cut observation repeatedly. For a split of a triangle-free graph into at most four positions and at most seven positions with at most one crossing edge, colour the first side properly and the other with at most one uncut edge. Flip a side to cut the crossing edge. Such a graph cannot contain the link of a retained free root. In particular a stable set of size at most four needs at least two positions of weight two. For size four this follows from the cut observation. For smaller sets it follows from minimum degree two and triangle-freeness.

* If r=6 the cut observation already applies to H.
* If r=5, deleting any v of R leaves at most one crossing edge. The root must drop. Its nonempty retained stable set has size at most four, yet R has at most one weight-two position.
* If r=4, exactly two vertices have an exit and hence weight two. Choose either one. At most one crossing remains, forcing root loss. Only one weight-two position of R can remain.
* If r=3 the three positions induce a path, since all have internal degree at least one. Choose the middle. If x survives, neither endpoint can remain in its link, since each has at most one remaining neighbour there. This leaves at most seven positions. If x drops, the two nonadjacent endpoints contain no nonempty stable set.
* A singleton is impossible. For r=2 the two positions are adjacent tens with one external neighbour each. Choosing one cannot drop the root, since a singleton cannot be stable. The other cannot remain in the retained link. Thus the external neighbour of the chosen position cannot be light, since its loss too would leave at most seven positions. The two external neighbours are distinct by triangle-freeness. The weight budget of six forces both to be nines, and every other position to be light.

Every ten therefore sees exactly two other tens, adjacent, two nines and six lights. The resulting triangle of tens has pairwise disjoint light neighbourhoods, since a pair shares only the third ten and a nine. There are at least 18 lights and two nines. Hence F≤14 and M≤111. But for a ten with root loss only the stable pair can remain, and eight positions with total weight two are omitted. This costs at least 10+56+2−16=52, forcing M≥112.

### Finishing with eights and nines

At eight the choice of any v forces loss of the root. At nine some v has the same effect, by the nine-link argument in [Order27.md](Order27.md). There is no nonempty stable set once the root is lost. Its vertices would all have weight one and no exit. The smaller side of this nontrivial partition has at most four vertices. Both sides have at least four by minimum degree two and triangle-freeness. The cut observation applies.

Thus every root loses its entire link. By Mantel, M≥108+s+4w for both degrees. Summing gives 13F≤q(M−108)≤q(F/2−4), impossible for 0<q≤26.
