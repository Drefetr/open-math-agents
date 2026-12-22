# Order 67 · Eight nines and the triangle count

Assume [the order-23 reduction](Order67Exclude44.md) and maximum degree nine in Q. Choose a nine maximising its residual edge count e. When the number b of nines is eight we prove **e ≥ 37**. This removes five rows from domainCharge.csv, leaving 181 maximum-nine profiles in domainNineLimit.csv.

## Equality in the rank bound

Suppose e ≤ 36. Every nine has t − s ≤ 12 because its residual edge count is 20 + b/2 + t − s. Here t counts link edges and s counts neighbours of degree nine. At each eight, t − s ≤ 8 by the [light-link argument](Order67Transfer.md). The sum of s over all vertices is 9b. Consequently

    3 · 96 ≤ Σ t ≤ 15 · 8 + 8 · 12 + 9 · 8 = 288.

The lower bound is the triangle-edge rank inequality. Every individual bound must be tight.

## Matching three corners of each triangle

Enumerate each permitted eight- or nine-link of maximum degree at most four. Mark precisely t − 8 or t − 12 positions respectively as nines. At an eight, degree-four positions must be marked, and any unmarked position has at most one unmarked neighbour by the diamond exclusion. At a nine, a position of degree four must be marked if it fails the earlier [endpoint obstruction test](Order67Census.md) against every eight-link.

An edge vw matches the link r at v to the link h at w. In r let x name w, and in h let y name v. Their marks must match the degrees of the opposite roots. Try every mark-preserving bijection between the neighbours of x and those of y. This keeps the identities of all common neighbours.

If a common neighbour u maps to p, there must be a third link at that vertex in which v and w occupy the same ordered pair of positions in the matches from both endpoints. To test this, record the possible third links and ordered positions from (r,u,x). Intersect with those from (h,p,y) after reversing their positions. An empty intersection eliminates the edge match. Remove links with a position having no match and iterate. Real matches cannot be the first ones removed, since each triangle supplies its own third link.

| Marked links still present | Upper bound on nine neighbours of an eight | Upper bound on nine neighbours of a nine |
|---:|---:|---:|
| 195 | 4 | 4 |
| 58 | 4 | 4 |
| 32 | 4 | 3 |
| 21 | 4 | 2 |
| 13 | 4 | 1 |

Counting the eight-to-nine edges from the two sides now gives at most 60 but at least 64. This is impossible.

## A second restriction independent of b

There is no triangle-free set of twelve vertices in Q in the maximum-nine branch. The [first-round exchange calculation](Order67Exclude44.md) applies to its eleven-position complement, leaving only code 8624533838211272 with all weight lower bounds at most one. Regenerate the orientation clauses using cuts.cpp. For each position, every clause all of whose alternatives contain that position requires a row through it. The minimum-cover calculation in proof.bound, allowing arbitrary triangle-free masks and starting at zero weights, yields lower weights

    1, 0, 0, 2, 2, 0, 2, 0, 0, 2, 2.

Any entry above one contradicts maximum degree nine.

## Reproduction

Run the following from order67_exclude44 with the earlier first-round catalogue and sibling proof directories.

    bash replayNineLimit.sh

These are computer-assisted restrictions outside Lean. Neither proves the general maximum-nine case impossible.
