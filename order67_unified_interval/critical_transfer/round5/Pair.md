# Two light positions in one prescription

Use the order-26 hypotheses and small-link rows of [this round](README.md).
All degrees and adjacencies below are in the individual witness Q. A light
vertex has degree eight, a heavy vertex degree at least nine and a large
vertex degree at least ten. The following five population IDs fail.

| M | E_Q | n₈ | n₉ | n₁₀ | n₁₁ | n₁₂ |
|---:|---:|---:|---:|---:|---:|---:|
|113|18|9|16|1|0|0|
|113|18|10|15|0|1|0|
|113|18|10|14|2|0|0|
|113|18|11|12|3|0|0|
|114|20|9|16|0|0|1|

## One common centre at a time

Take adjacent lights x,z and a common neighbour v, heavy in the rows
used here. Put S = N(v), U = V(Q) ∖ (S ∪ {v}). Prescribe all edges
on S ∖ {x,z} blue in Q−v. The [closed-star rule](../round4/LightStar.md)
works at order 26 as well. A good colouring with this prescription would
extend by making the spokes from v into S ∩ N(x) blue and the others red.
The blue positions are independent. Among red positions x has no link
neighbour and all other link edges are blue.

Choose an induced failure minimal outside the prescribed set. Every
unprescribed vertex retained has degree at least eight by the
[restoration argument](../RoundTwo.md), so x,z are both missing. The
[ten-position extension](../round3/Local.md) applies to our triangle-free
prescribed set of order at most ten by [Exterior](Exterior.md). At least
eleven unprescribed positions remain, all in U. Thus at most
25−deg(v)−11 = **14−deg(v)** positions of U are missing.

From x's link, work on the positions in U, obtained by removing v and
its link neighbours. Each has lost x. Repeatedly mark a position of
degree p missing when at least p−8 of its link neighbours are z or
already marked missing in U. This records necessary omissions. For a
large position use any upper bound D on its degree. Let r be the number
marked and c the number of these adjacent to z. From z's link get r′,c′.
Both computations concern the same failure. The two lists intersect
only in common neighbours of x,z, so

    r + r′ − min(c,c′) ≤ 14−deg(v).

Try all bijections between the common positions seen at the two ends,
matching large flags. [PairLinks.py](PairLinks.py) uses the weaker
right side five at a nine and four at a large position. Test the
inequality at every common centre under the same bijection. Failures
at different centres need not have the same vertex set. If k large
vertices exist, and the two light ends see f and f′ large vertices
with j in common, also require f+f′−j ≤ k.

## Exact local check and counting

[Pair.py](Pair.py) uses the oriented small rows from [Links.cpp](Links.cpp),
allowing at most k large neighbours at any root and D as in the table.
A profile consists of the light and large neighbour counts and the
sorted triples (large flag,r,c) at one directed light-light edge.
For a fixed M try all ordered pairs of these profiles. At three tens remove
a whole row if one of its directed profiles has no partner and repeat to
stability. Realised rows support each other at every step. The table
reports the final count at three tens and the initial counts otherwise.

| M | k | D | Profiles | Possible ordered counts (light,large) at the two ends |
|---:|---:|---:|---:|:---|
|113|1|10|5|none|
|113|1|11|6|none|
|113|2|10|18|(1,0) and (1,2), in either order|
|113|3|10|10|light degrees at most two with at least one end of degree one|
|114|1|12|6|none|

Every nine in the same input sees at most four lights. Its codegree
with a large neighbour is at most five, and at five at least four
common neighbours are heavy. These assertions are checked separately.

With only one large vertex v the lights are independent. Let a and b
count lights and nines, h the nines adjacent to v and D = deg(v). Counting
light-nine edges requires 8a−(D−h) ≤ 4b. This already fails for the
eleven and requires h ≤ 2 for the ten. For the twelve we have h ≤ 4,
also by [Exterior](Exterior.md). At h ≤ 4 every nine adjacent to v
has codegree at most four with it, since there are only h−1 other
heavy positions. In the link at v the D−h lights require at least
2(D−h) edges to the nines by minimum codegree. There must also be at
least two edges among the nines by the cut test, using the partition
into lights and nines. This needs 2(D−h)+4 ≤ 4h, impossible.

With two tens every light-light edge has both endpoints of light degree
one. Together they have two light and two large incidences. An isolated
light in the light subgraph has at most two large incidences. Thus the
ten lights require at least 10(8−2) = 60 edges to the fourteen nines.
At most 56 are available.

With three tens the light graph has components of at most two edges,
each an isolated vertex or a path. Thus it has at most ⌊2·11/3⌋ = 7 edges.
Each ten sees at most eight lights. Indeed, consider a ten-link with
at most one heavy position. Since every position has link degree at least
two, the heavy position must exist and the light subgraph can have no
isolates. A single-edge component would force a triangle with the heavy
position. In each two-edge component both leaves see the heavy position
and the middle cannot. The link would be bipartite, impossible.
Counting the 88 light incidences thus gives at most 14 inside the lights,
24 to tens and 48 to nines, a contradiction.

Run after generating the seeds and raw oriented output in the round replay.

    python3 -B critical_transfer/round5/Pair.py "$work/seeds" "$work/oriented"

The argument is computer-assisted and outside Lean. It uses no assumption
that an individual Q exhausts the union and no exterior histogram choices.
