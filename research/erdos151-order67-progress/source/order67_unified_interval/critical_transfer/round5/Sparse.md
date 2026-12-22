# A price for the light subgraph

Use the order-independent part of [the sparse complement proof](../round4/Sparse.md).
If X is triangle-free in Q, a successful choice of heads in its
vertex complement colours all of Q. Thus the complement has at least
24 edges. With twelve complementary vertices and 24 edges, it has
fewer than eight triangles. This is the sufficiency theorem proved
there by deletion and the head enumeration, including the small
orders. The replay compiles [Sparse.cpp](../round4/Sparse.cpp)
and compares the full transcript. No order-25 light-count bound is
imported.

Let L consist of the l degree-eight vertices of Q, with b edges and
t triangles among them. Starting with L, remove one vertex of a
remaining triangle until the set is triangle-free. The complement starts
with M−8l+b edges. Each removal adds at most six edges to it, since at
least two neighbours of the moved vertex stay behind at that step.
There are at most t steps. Consequently

    2b + 12t ≥ 2(24 − M + 8l).

For the price indexed by 3000 count at a light root one unit for each
light neighbour, plus two units per common light neighbour on each
such incidence. Summing gives the left hand side. This works even if
the lights contain triangles, as allowed by the 116-edge filter.

## When M is at most 115

The local rows in [Verify.py](Verify.py) at 112 through 115 satisfy
the following tests. A light sees at most three lights and has at most
twelve link edges. Every light-light edge has all common neighbours
heavy. There are three of them unless the light root has just one
light neighbour. Thus t = 0 and the heavy graph has

    m = M−8l+b ≤ M−8l+floor(3l/2).

For M at most 114, l at least fourteen would give at most 23 edges.
At M = 115 the only possibility with l ≥ 14 is l = 14 and b = 21,
giving m = 24 on twelve vertices. Then every light has three light
neighbours. Each of the 21 light edges belongs to three triangles.
The light link sizes sum to at most 168, counting these 63 triangles
twice. There are at least 116 triangles by [strict rank](Rank26.md),
so at least 116−168+63 = 11 are all heavy. This contradicts the
twelve-vertex result. In particular the rows marked sparse in
[Populations.csv](Populations.csv) fail.

For the proof without exterior assumptions at 112 and 113, [Floor.py](Floor.py)
checks the two necessary light restrictions anew on the larger list
without neighbour caps. The inequality m ≥ 24 already suffices there.
