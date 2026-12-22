# Original H=33 with two inactive lows

Work in the noncolourable branch with a=32. Write I={u,v} for the
inactive lows and m for the **current** number of marked edges between
A and its complement. Use [Layer](Layer.md) and [Normal](Normal.md),
including the width caps at the unchanged triple (a,e,D). Their 24
remaining triples here have e=18,20,22 and 0≤D−e≤7, with D<a. Each
active deletion colours the residual marked graph. The widths, degrees
outside A and crossing counts below refer to auxiliary hosts. Join the
results on the original triple only.

## Normalization

Apply the move of Normal whenever possible. Allow a further move at a
high x with three marked neighbours u,v,y where y is high and uv is
unmarked. Each spoke is in a triangle, so both u and v see y and they
do not see one another. Give xy a plus and xu,xv a minus. Discard
orphaned chords as in Normal. Neither destroyed triangle contains a
low-low edge. Repeat both moves to stability and complete among highs.
This preserves H,a,E,e,D. At marked degree two the spokes to u and v
are impossible unless uv is marked.

In the resulting host either m=0 or 2≤m≤D−e, since each crossing
triangle uses two crossings. In the second case split on adj, the
indicator that uv is marked. Use j for marked degree into A, s for
marked degree into I, and h for total marked degree. Each inactive
low has s=adj and has no bare neighbour in I if adj=1. For highs,
restore any intermediate s=1 column by exact interpolation between
s=0 and s=2 before adding the following conditions.

When uv is marked, highs with s=2 are pairwise nonadjacent by
K₄-freeness. Thus their h−j−s high stubs cannot outnumber those
from s<2 (left). For x with (h,j,s)=(3,0,2), the unique marked high
neighbour y sees exactly one of u,v by the triangle requirement and
K₄-freeness. Hence the number of these x is bounded by the high stubs
from s=1 (q3). Also x is a leaf of the link at y. If j at y is zero
this link is nonbipartite by Normal. An odd cycle uses at least five
non-leaves, so count at most h−5 such stubs there (leaf).
For (3,1,2), the active neighbour sees exactly one of u,v. Each such
active-to-I marked edge can serve at most four x since its active
endpoint has at most five marked crossings (uses).

## Changing two copies in the triple

At 2≤m≤7 first test the **unchanged** Normal thresholds 3 and 4 at
U=1378. They fail on every cut. Thus, in the notation of Layer, the
eighth largest modified Q is 0 or 2. Seed both inactive lows and the
eight expensive highs. Every exterior seven is seeded. At zero break
ties avoiding any of the postponed vertices below, which all have Q=0.
There are at most twelve such vertices since each sees u as well as v.
At adj=0 use the ordinary construction.

At adj=1 add uv in both starter selections that lack it. This costs
2·116=232. Each starter selection joins only vertices within the same
paired colour block, and in either changed selection u,v were in
different blocks. No triangle becomes fully selected. Coverage holds.
Use the usual covering extension through six on the ordinary highs.
There is no seven-position extension with modified starter bits.

Postpone the following highs to the end. They are pairwise nonadjacent.

* For (2,0,2) select no spokes. The surplus is −2.
* For (3,0,2) choose just xy in the selections missing the chord from
  y to its unique neighbour in I. That chord was covered, so at most
  two copies are needed on three spokes. The surplus is at most −1.
* In the additional level price, postpone (3,1,2) too. Choose one copy
  of the exterior spoke to the inactive low meeting its active neighbour.
  This covers the only exterior chord of a mixed triangle at x. The
  exterior surplus is −1 on two spokes.

Every exterior triangle sees one or two chosen edges, and every
exterior chord of a mixed triangle is covered. The zero surcharge in
[CrossCoverage](../../../order67_lower33/CrossCoverage.md) still applies.
By [Lower32, formula (4)](../../../order67_lower33/Order67Lower32/Order67Lower32.md)
each unit saved reduces the score by 102. The unchanged legacy score
and the other simultaneous comparisons are independent of these choices.

## No marked crossings

Here another signing gives a sharp reduction. Let X,Y be the marked
high neighbours of u,v. When uv is marked, freeze the triangles on uv
and its common pages X∩Y. Give all other I-high marked edges a minus.
When uv is unmarked give **all** those spokes a minus, even on common
neighbours. In X∪Y give a marked high-high edge a plus if both ends
lie in X or both lie in Y, and a minus otherwise.

A high triangle within X∪Y must meet both exclusive parts since neither
neighbourhood contains a triangle. It has both signs. A triangle at
one inactive low has a positive high chord and a negative spoke since
common pages of a marked uv are independent. The triangles at both
inactive lows are frozen. Restore the other highs one by one using the
single-selection extension through seven from Lower32. Their earlier
marked neighbours are all high so no frozen edge needs a bit. Delete
negative edges. Each signed triangle leaves a positive edge, now bare.
Every other triangle survives. All new bare edges are high-high.

If a frozen book remains and b(u)<5, keep one page's spoke to u as a
bare edge and delete its spoke to v, discarding uv if it becomes
orphaned. The same move works interchanging u and v. Each removed
triangle is covered by the retained bare edge. No endpoint becomes
high. These moves can change inactive bare degrees while preserving
H,a,E,e,D. Complete again only among highs. Either the exterior is
pure or there remains a book with b(u)=b(v)=5 and 1≤l≤7 pages, since
5+l+1≤13. The book triple above uses only the first postponed type.
The pure case does not need any starter deduction.

## A second comparison on the same book

For l pages the original book width W is congruent to e+2 modulo four,
since there are 4a+e/2+2l+1 marked edges. Use the applicable Layer
cap B rounded by this congruence. Also form a graph by deleting all
page spokes and keeping uv bare. Any safe set there was safe before.
This graph now has **35 highs**. Use only generic comparison bounds on
it. Its width W' is W+2−4l. Individual weights become 2b on the old
highs and 2b+2 on I and stay unchanged on A.

At an active bare five use the weak bound of [Order24](Order24.md)
on these new weights, with right side 8·58+5·76−F(18)=760.
Replace the grouped high-root rows for the 33 old highs by the
corresponding rows on this new graph. All old highs are now pure.
At bare degree b the floor is 4T₁₂(66−b) when a neighbour is active.
Otherwise take its minimum with 18+4T₁₂(65−b) as in Restart. Use
U=B+2−4l for these roots only. Count twice the neighbouring weights
along old bare edges, with active upper weights 13+b. The previous
slackH budget covers their excess since all active incidences to
highs are bare. All other original rows, including the original
allHigh and the triple, are still imposed on the 33-high book host.

## Exact replay and projection

Run `python3 -B Two.py` after [Normal](Normal.md), with the same build
prerequisites. [Two.json](Two.json) supplies integral prices. The
unchanged alternatives use Normal.json. The replay checks price signs,
degrees, bounds and positive family allowances as in Layer. At scale
10⁸ the largest corrected numerator for e=20,22 over the applicable
cases is **−537052333**. Thus all sixteen of those triples fail.

[Two.csv](Two.csv) gives one corrected numerator for each alternative
at each cut. A nonnegative entry is an open test. At e=18 the remaining
possibilities in the auxiliary hosts are as follows.

| D | m=0 after signing | 2≤m≤D−18 after normalization |
|---|---|---|
| 18–19 | four pages | impossible |
| 20 | four pages | threshold 0 |
| 21 | impossible | threshold 0 |
| 22–25 | impossible | uv marked and threshold 0 |

Here zero threshold means at most seven highs have exterior marked
degree at least four, taking the eighth largest modified Q as threshold.
The m=0 column describes the result of the extra book signing from a
normalized zero-crossing host. For e=18 the critical excess is also 18
by the strict mixed bound at a=32.

[Original4.csv](Original4.csv) marks these exclusions as Two.
[Routes4.csv](Routes4.csv) intersects parent masks with the 125 open
original IDs. Other fields remain outer ranges as in Bridge.
[States4.csv](States4.csv) records the resulting 191 states and the
first reason for all exclusions. The 552 surviving detailed records
do not assert that there are graphs realizing them.

| Reduced H | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| States conditional on original H=33 | 4 | 24 | 51 | 39 | 25 | 19 | 17 | 12 |
