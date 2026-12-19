# Restoring the inactive lows at H = 35

Run `python3 -B Inactive.py` in this directory. The audit uses the same input
as [Model.py](Model.py). It tests an outer projection of contact patterns in
the completed, reduced host. It makes no removal on its own and is outside
Lean.

## Inherited safety

Take a hitting set of active vertices, so that no minimal marked witness
survives. The induced remainder admits a red/blue colouring with no
monochromatic triangle. This applies to the actual terminal deletion set
and to every independently justified hitting set. A greedy run of length
one only certifies its chosen deletion. The separate support argument is
what permits arbitrary singleton deletions when all witnesses span.

The remainder includes both inactive lows at support 30, or the single
inactive low at support 31. Keep all original bare and marked labels. In
each comparison consisting of one colour and all inherited bare edges,
an independent set is safe. Indeed, every surviving triangle retains an
edge of that colour. The independence number is at most 13. After deleting
the closed comparison neighbourhood of a surviving vertex the cap is 12,
as one can adjoin that vertex. A second such deletion gives 11 by the
same argument. Alternatively, deleting a pure root and its full host
neighbourhood lowers the safety cap to 12 even before finding a colouring,
since a surviving safe set can be enlarged by the pure root.

For the direct restoration rule, start from any safe set after temporarily
removing the inactive lows. Each restored low must have no bare contact
in that set, and its neighbours there must span no edge. For both to be
restored, their mutual edge cannot be bare. If it is marked, none of their
common neighbours may be retained. These conditions are sufficient and
necessary by listing the triangles through one or both restored vertices.
This test concerns safety only. The comparison argument uses a colouring
chosen with the inactive vertices present. No extension of an arbitrary
colouring across the restored vertices is assumed.

## Enumeration

Let I be the inactive lows, A the actives, and Y the pure highs. Every low
has positive marked degree since diameter two gives total degree at least
six. The marked link of a positive vertex is triangle-free and
nonbipartite by [MiddleAudit](../../integration/MiddleAudit.md). Thus its
order is at least five. There is at most one mixed high in these data, as
checked on every applicable refinement.

Use the profile `(m,S,f,g,h,ai,am,ii,im,mm)` from the refinement table.
Here m counts mixed highs, S is the total marked degree of I, and f,g,h
count mixed highs of marked degree 5,6,7. The last five entries count
marked edges of the indicated class pairs, with a, i, m denoting active,
inactive and mixed. The marked crossing count is ai + am.

1. Label the inactive lows and split S into their marked degrees in
   5 through 13. For their mutual edge and their edges to the possible
   mixed high choose absent, bare or marked, respecting ii and im. All
   edges in a triangle on these three positions must be marked.
   Two marked degree-five stars cannot meet in a marked edge by the
   degree-five rank argument of MiddleAudit.
2. For each inactive low choose a bare degree from zero through five,
   requiring total degree 6 through 13. Deduct the chosen exterior edges.
   The remaining marked count goes to A. Split the remaining bare count
   between A and Y. The two marked margins into A sum to ai. If an edge
   to a mixed high is marked, allow its required common neighbours only
   from the possible exterior triangle and the two available marked
   margins into A. The mixed bare slots suffice even at bare degree six.
3. At support 30 form the **same** A table for both inactive lows.
   Each of the 30 positions has one of three labels from each low,
   M for marked, B for bare and N for absent. Enumerate MM, MB, BM and
   BB. The margins determine all five other cells uniquely. Their
   nonnegativity is automatic after enforcing both marked and both bare
   margins, since the two degrees sum to at most 26. Use the same
   construction with only B,N on Y, so the pure intersection size runs
   from zero to the smaller pure margin. The mixed position contributes
   one more common neighbour exactly when both lows see it. Deleting
   a specified active position removes a single cell occurrence from
   this joint table, preserving the labels at every other position.
4. An absent mutual edge needs at least one common neighbour by diameter
   two. A bare one needs zero. For a marked one every common neighbour
   must have both labels marked. Their count is at least one and at most
   the smaller marked degree minus three. Indeed they form an independent
   set in each marked link by K₄-freeness. A triangle-free graph with an
   independent set missing at most two vertices is bipartite. When the
   remaining pair is adjacent, each independent vertex sees at most one
   end, and when it is nonadjacent the two classes are immediate. A
   five-link is a five-cycle, so there are exactly two common neighbours
   at a degree-five end. All these tests use the full host before any
   deletion. Diameter and positive marked link bounds need not persist
   after deletion.

The checker counts A tables a second way by assigning the second low's
marked and bare neighbours to the three parts defined by the first.
It also compares explicit overlap counts against the closed formulas.
With an absent edge all combinations pass except the empty overlap when
the mixed position is unshared. With a bare edge only the empty overlap
passes. With a marked edge only MM may be nonzero in the overlap on A,
and the pure intersection must be empty.

## Results

| Support | Records | Refinement/X choices | Distinct profiles | Absent or single | Bare | Marked |
|---:|---:|---:|---:|---:|---:|---:|
| 30 | 30 | 319 | 32 | 864256 | 3150 | 66313 |
| 31 | 117 | 1964 | 25 | 553 | 0 | 0 |

The last three columns count patterns once per distinct profile,
distinguishing the two inactive labels. The single row at support 31
has no mutual edge. Counts ignore permutations inside A and Y. Every
profile has a surviving pattern. At support 32 there is no inactive
position. The projection retains the two lows' shared A and Y contacts
and the mixed position itself. It does not place all other neighbours of
the mixed high, enforce adjacency among the common neighbours, or test
the restoration rule on all safe subsets. Passing these counts gives no
graph or colouring. The separate inequalities in Model use necessary
conditions on the enclosing population and apply without choosing a
particular pattern.
