# Simultaneous mixed contacts at three bare edges

This is an intermediate necessary test in the reduced 110-edge layer. It uses
only the original contact floors in [Weights110.cpp](../../Weights110.cpp).
The 372 rows at B = 3 in [Survivors.csv](../../Survivors.csv) have 124
distinct keys (D,u,m5,m6,m7), each occurring at all three critical excesses.
The test removes six keys, hence 18 rows. It leaves 118 keys, including four
pure keys. A remaining key need not come from a graph.

## The short reason for the six exclusions

Use the notation and assumptions of [the 110-edge test](../../README.md).
Let M be the graph of marked edges among the mixed vertices of Y. All other
vertices of Y have marked degree zero. For an exterior vertex x give each
single hit via a marked contact the following coefficient in the loss.

| Condition on x | Coefficient |
|---|---:|
| Isolated in M | 30 |
| In an induced five-cycle of M | 12 |
| Otherwise | 15 |

In the [private group proof](../../../../critical_transfer/round3/README.md)
replace the subtraction of 12 times the number of marked singles by the sum
of their coefficients. At any anchor these singles induce a triangle-free
graph of order at most five. Any edge among them lies in a triangle with
the anchor, hence is marked. The graph is therefore induced in M. If it is
bipartite, take a larger part into W, putting all global isolates there.
For the other vertices the coefficient is at most 15, so the chosen part
has size at least the sum of coefficients divided by 30. The remaining
vertices go into the private group. The only nonbipartite possibility is an
induced five-cycle. Its coefficient sum is 60. Discard one vertex and put
two in each part, as in the original proof.

Consequently the original bound on q holds with this new subtraction.
The bound on the clipped hit count, including the extra unit for a
nonempty group, also holds. Indeed for first and second part sizes i,b and
group size l one still has 2i+b−l ≥ 1. Enlarging the anchor set raises the
score by at most 60 per incidence, since a singleton becoming a multiple
costs at most 30 plus its coefficient. Thus all three exchange rules, the
charge floors 60,0,0,78 through k = 3, and the budget 2916−450u remain valid.

At D = 40 and u = 1 the six excluded keys have m = 5 and c = 19. Their
mixed graphs have (5m5+6m6+7m7−c)/2 edges, between six and eight. They
cannot be induced five-cycles. Thus a uniform coefficient 15 is valid.
With the simultaneous profile test below, the coarse bound of Check110
rises from 2268 to 2505 on each key, above 2466. This calculation uses
only the edge count of M. The full link test also gives 2505 and rules
out no additional keys on the original profiles.

## Common contacts and active links

Use a single sorted list of mixed triples (p,j,k) recording marked degree,
marked contacts to A, and all contacts to A. Each satisfies

    max(0,p−m+1) ≤ j ≤ p,    j ≤ k ≤ j+13−p,    sum j = c = D−20−u.

Use every row (H,a,b,d,n,L) of the original profile test. Here the last
five entries count contact numbers 0,1,2,3,4 or more. As in Check110,
discard n+L = 15 with a+b ≥ 6. The overflow beyond four is R = 99−u−H.
Subtract the actual five counts and overflow of the mixed list. Negative
remainders are forbidden. Enumerate the remaining L pure contact numbers
from 4 through 13 in nondecreasing order with exactly the remaining
overflow. The recurrence in `overflow` retains their cheapest completion.
The bound on total excess above three, L+R, prunes the mixed list recursion.

The graph M is simple with degrees p−j. Expose one vertex's remaining
neighbours at a time. Unprocessed vertices with equal triples and equal
neighbour sets among processed vertices can be permuted freely at that
step. Test K₄-freeness and apply [Peeling](../../../../inactive_recurrence/closure43/Peeling.md)
and [Tight](../../../../inactive_recurrence/closure43/Tight.md) to every
nonempty subset S. Its edge count is at most the sum of p−5 there, strictly
less if S has no degree-five vertex and fewer than three degree-six
vertices. Here degrees refer to the whole marked host. Bounds already
implied by the K₄-free Turán bound are skipped.

By [the rank argument](../../../../integration/MiddleAudit.md) the link on
the p marked neighbours of a mixed vertex x is triangle-free and
nonbipartite. It has no isolates since each marked edge lies in a triangle.
Start with an induced shortest odd cycle and add each remaining position
with an arbitrary independent neighbourhood among earlier positions. Up
to isomorphism this yields 1, 2, 16 links for p = 5, 6, 7. Split the
positions into j active and p−j mixed. The latter must induce precisely
the graph on the neighbours of x in M. At x retain the following data.

* For each mixed neighbour y record the number of active positions joined
  to y in the link, in increasing order of the index of y. This equals
  the number of common active neighbours of x and y. Any common neighbour
  gives a triangle, so both incident edges are marked. The entries at
  opposite ends of every mixed edge must agree. Together with the common
  neighbours in M they witness at least one triangle on the edge.
* Record the sorted degree list of the graph induced by the j active
  positions of the link. Bare contacts are isolated among all k contacts.

Half the sum of both lists over all vertices is the number of triangles
using both A and Y. It must be at least c by independence of the crossing
columns of the triangle incidence matrix. Adding the triangles of M gives
at least c plus the edge count of M by independence of all columns meeting
Y. The search joins compatible lists on every edge and checks both bounds.
It does not identify individual active witnesses across distinct links.

## Pricing and replay

Use the general loss formula from the 110-edge test with the coefficient
above. At the k contact positions the hit multiplicities are exactly the
active degree list padded with zeros. All these hits come from marked
contacts. Deduct their number from both the total hit count and the
marked hit count. Given H' remaining hits, L' marked, distributed across
25−k positions, relax the identities of hits. With s singleton positions
and r repeated positions, loss in this region is bounded below by

    30(2(H'−s)−3r) + coefficient × max(0,L'−H'+s).

The first term counts multiplicities above one and above two. The second
fills singletons with bare hits first. For each s take the largest possible
r, the smaller of 25−k−s and floor((H'−s)/2), requiring r positive if
H' exceeds s. One may lower degrees above nine to nine by deleting hits
outside the contacts. A position of multiplicity two becoming a marked
singleton saves 30 and adds at most 30. All other deletions also weakly
decrease loss. At most six hits from any one contact are internal to the
list. Degree nine has maximal price, and we drop all endpoint deductions.
Minimise over the numbers of eights among marked and bare contacts, then
apply the original floors. All costs and comparisons are integers.

Run `python3 -B MixedGraph.py > replay.csv` here with assertions enabled
and GNU C++17 available. Compare the result with [MixedGraph.csv](MixedGraph.csv).
The script regenerates the 313 profiles, checks each witness and verifies
the six exclusions. The columns `coarse` and `cycle` use Check110's mixed
loss, respectively with coefficient 12 and with 15 whenever the mixed
edge count or order rules out an induced five-cycle. Both use the same
exact profile accounting and pure prices as the full test. The `cost`
column gives the minimum of the joint relaxation including links.
The last five fields are JSON arrays. Mixed indices are zero-based, the
pure histogram runs from k = 0 through 13, and the link data follow the
two lists above.

For stronger contact profiles pass rows in the same six-integer format to
`solve(D,u,m5,m6,m7,rows)`. This returns a minimum-cost witness within the
budget, or `None`. The function `minimum` also permits over-budget results.
The iterator `options` gives one cheapest witness per passing pair of
mixed list and profile. Branches whose sum of local lower bounds already
reaches the incumbent are unnecessary when minimising.
