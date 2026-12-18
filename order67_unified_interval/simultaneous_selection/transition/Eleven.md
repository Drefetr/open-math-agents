# Eleven marked crossings

Continue [SmallCut.md](SmallCut.md), assuming **r≤9** in the signed
host. The table extends by one row.

| m | Crossing degrees in O of all vertices with positive marked degree | Marked edges in O |
|---|---|---|
| 11 | 11 or 7,4 or 6,5 | None for one vertex, required for 7,4 and optional for 6,5 |

In particular after completion, r≥3 implies m≥12 in this range of r.
If r=2 and m=11, the total degree slack of inactive lows is at least
three. At 33 original highs, when a≥25, every signed successor has
r≤9, including before completion. The condition on m for r≥3 uses
completion, and then carries back to the original cut by monotonicity.

## Exterior colouring choices

Use all choices from SmallCut. Three further tests suffice.

* **Pair.** Apply Flip on a designated exterior edge, and choose its
  colour either way, holding every other colour fixed. This gives
  a pair of good colourings differing just at that edge. The same
  property holds on any list of joining edges even if some of them
  are fictitious. Assign the fictitious colours freely.
* **Star.** Write x for a pinned row with at least three joining edges
  to exterior rows. It has at least five active neighbours as well.
  Thus x is one of the at most nine vertices of O with marked degree
  at least eight. On any specified star in O containing x (including
  as a leaf), all spokes may be red. In a minimal failing induced
  subgraph containing the star there are at most eight further
  vertices, by the degree-seven extension. The centre has at most
  eight nonneighbours, so apply the Path17 head construction.
* **Head.** With this same x, let y be a nonneighbour in O. Select any
  nonempty set U of common neighbours. All edges from x and y to U
  may be red together. A minimal failure containing x,y,U has at
  most eight further vertices. If x or y has at most eight
  nonneighbours, use it as pivot and leave the other headless.
  Otherwise both miss every further vertex. Delete y, use x as
  pivot and restore y by copying x.

## Free case and single pinned row

Use the two tests of SmallCut. If there is no pinned row and the
position graph has more than one component, the smaller component is
a column five-cycle and extends for every exterior colouring. Apply the
earlier argument to the other component. The same reductions by
removing a row and by the edge counts apply to eleven positions. We
can also omit a row's singleton-column positions if the row has at
most one other position. Its bipartition always extends a prescribed
sign on one position, and the removed positions have no Y links.
Removing these positions cannot disconnect the remaining graph.
This reduces to the previous coverage.

For one pinned row x leave x frozen, and use exactly the same test
on up to six free positions unless some other row is nonbipartite
after including x, a case handled below. As before only the active
columns of the free positions matter when recording x. In particular
the five lower bound on its full number of crossings applies even if
the displayed row has fewer than five.

Run `python3 -B Eleven.py` in addition to the earlier replay. This
imports SmallCut.py and extends the exclusion test to use Pair, Star
and Head. For Pair the bit set of bad colourings must contain no
pair differing precisely on a particular coordinate. For Star and
Head require that setting all indicated colours red avoids the bad
set. These latter two tests are only applied with row zero pinned
and at least three actual joining edges at row zero. For Head,
nonadjacency of x and y follows from an active column common to
them and some vertex of U, by K₄-freeness.

The free case can discard joining lists improved lexicographically
by swapping two rows with the same active columns. Indeed every
maximal choice of the extra single-intersection edges is included,
since at each forbidden triangle an edge omitted by that maximal
choice can be omitted in the generation. All images under equal-row
swaps of such maximal choices are also maximal. It is enough to
test their lexicographically least images.

## Two pinned rows

Freeze x, then y whose internal row graph is nonbipartite after
including the position for x if xy is present. Freeze xy whenever
present. The two rows have at least five and four original positions
respectively. Thus at most two other crossings remain. Use a good
colouring of O, requiring xy to be flippable when present, so its
other two triangle edges have opposite signs.

If xy is absent, y has at least five original positions too. There
can be only one further crossing za. When both frozen rows force its
sign, give zx and zy the same colour by Path. When xy is present,
at most one frozen row can force any one further crossing by
K₄-freeness.

Only the case of two further crossings with xy present needs more
care. A crossing forced by x is assigned the opposite of its joining
edge to x, and similarly for y. If the two crossings have no link, or
at least one has no forced sign, they can be assigned. Otherwise the
two cannot be forced by the same frozen row, by K₄-freeness.
If they share an exterior row z, their forced signs are opposite
by the Flip condition on xy. The only remaining possibility consists
of two crossings za,wa at a common active column a, forced by x,y
respectively, with zw present. Then x,z,w,y form an induced square,
since all four vertices see a.

One can make this square red and simultaneously make xy flippable.
Consider a minimal failing induced subgraph containing the square.
If xy has no common neighbour, use Square. Otherwise x has at least
eight marked neighbours counting its five active neighbours, z,y and
one common neighbour. Any further vertex besides the square that
is not a common neighbour of x,y has degree at least eight, by
restoration. There are at most eight such vertices. If x or y has
at most eight nonneighbours, use that pivot with the opposite
square vertex headless. This gives a red square and the flip
condition because the whole neighbourhood is blue.

Otherwise there are eight further noncommon vertices and both
endpoints miss them all. The only exclusive neighbours of x and
y are z and w. By the common-neighbour restoration argument in
SmallCut's Flip proof, every common neighbour must also have degree
at least eight. This gives at least ten inactive lows counting x,
impossible. The simultaneous square colouring follows.

In this colouring assign both za and wa blue. Thus all remaining
crossings and all edges of O except possibly xy could be signed.
They must be absent. Counting the two frozen rows now proves the table.

## Replay totals

| Test | Boards | Unrestricted | Path | Flip | Square | Pair | Star | Head |
|---|---|---|---|---|---|---|---|---|
| Free, 11 positions | 3466 | 17728 | 64 | 0 | 0 | 6 | 0 | 0 |
| Pinned, 6 free positions | 89 | 174377 | 6296 | 91 | 255 | 5 | 20 | 11 |
