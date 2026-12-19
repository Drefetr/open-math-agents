# Order 26 requires at least 114 critical edges

**Individual theorem.** A K₄-free edge-minimal obstruction Q to a
red/blue edge colouring avoiding monochromatic triangles, with maximum
degree at most 13 and 26 vertices after dropping isolates, has at least
**114 edges**. This is a computer-assisted theorem. The separate
[proof without exterior bounds](#without-exterior-bounds) allows degree
13 and has no hypothesis on H, other witnesses or order-67 embeddings.

**Support theorem.** In the historical K₄-free order-67 host of maximum
degree 13 with no safe fourteen and 33–43 highs, if the critical union
has support A of order 26, **every witness spans A**. Thus the union
has excess **E ≥ 20** and every single active deletion makes the host
colourable. The completed reduced ledger must have **j = 1**. These
conclusions remove **3,746 of 6,480** order-26 records at H = 34–41.
The remaining 2,734 are an outer approximation.

The comparison revision is
[96ac27e](https://github.com/Drefetr/open-math-agents/commit/96ac27ea986b23e75eeb0a1afb66978af37bc26c).
Use the historical reduction and colour conventions of
[Dependencies](../../integration/round4/Dependencies.md),
[the integrated catalogue](../../integration/round4/README.md) and
[RoundTwo](../RoundTwo.md). All bare and marked labels are ambient.
A bare edge lies in no ambient triangle. A safe set contains neither
a bare edge nor a triangle. A high has at least six bare neighbours.
In the individual argument all degrees and all triangles are in Q.

## Individual populations

Write M for the edge count of Q and h = E_Q = 2M−208. Degrees are at
least eight by the seven-position cut lemma. The local slack argument
in [Rank26](Rank26.md) first gives even h ≥ 14, and the independent
order-26 calculation in No14 excludes 14. Thus 112 is the first M
requiring a new test. The same note proves T ≥ M+1 for the number of
triangles through 118 edges. This is used only on individual critical
graphs. The [path argument](Path26.md) uses a separate folded rank.

For an embedded Q, [Exterior](Exterior.md) rules out degree 13 using
the 41 vertices outside Q. It gives upper bounds 15,15,13,12,4 for
the sum of neighbouring degree excesses at degrees 8–12 and further
degree-dependent restrictions. Use those hypotheses for this table.

| M | h | Arithmetic populations | Integer price | Paired omissions | Sparse | Open |
|---:|---:|---:|---:|---:|---:|---:|
|112|16|64|64|0|0|0|
|113|18|84|80|4|0|0|
|114|20|108|85|1|0|22|
|115|22|136|5|0|83|48|
|116|24|169|65|0|0|104|

[Populations.csv](Populations.csv) keys each row by M, E_Q and the
counts n8 through n12. The enumeration solves Σ nᵢ = 26 and
Σ (i−8)nᵢ = h in nonnegative integers. Each rejected row records one
sufficient reason, even if more apply. A price references the integer
vector in the same row. The two other reasons use [Pair](Pair.md)
and [Sparse](Sparse.md). The 174 open populations are necessary
possibilities only. There is no inference from order-25 ceilings or
from the H = 42 prescribed-path search.

## Regenerating the small links

Call eights light, vertices of degree at least nine heavy, and degrees
at least ten large. The link at v is the graph induced on its neighbours.
Each edge lies in at least two triangles. Each link is triangle-free and
every bipartition leaves at least two uncut edges. The latter follows
by giving opposite spoke colours to the two parts and orienting to avoid
a single exceptional edge.

Use the order-independent local tests described in
[Rank, colour and degree hypotheses](../round4/Rank.md) and
[the seed proof](../round3/Cascade.md). These include the light-edge
codegree and diamond exclusions, triangle and pair recolouring, and
opposite-endpoint tests of TenPrice and No13. In a good colouring of
Q−v the link word must block all choices at v. Recolouring two adjacent
light stars with their exterior fixed preserves the set of actual words
inside the iterated candidate sets. Thus if a path never has both edges
blue in the last set, prescribing blue there really fails in Q−v.

[Seeds.py](../round3/Seeds.py) supplies 6,591 rows from the seven and
61 possible unlabelled links at eight and nine. [Links.cpp](Links.cpp)
uses the parser, component closure and pair masks of
[AuditCascade.cpp](../round3/AuditCascade.cpp). Choose every subset f of
the heavy positions m containing the required large positions. For root
degree d let S be its neighbourhood and U the other 25−d vertices.
The weight available on U is at most W = h−(d−8)−|m|−|f|. The embedded
test also requires |m|+|f| ≤ 15.

Take a smallest induced failure for each recorded path. The new
[omission limits](Path26.md) beyond v are 0,0,1,1,2 in order of M.
Outside the prescribed path all eights in S must disappear. Close
the missing set through adjacent nines, which lose v and a second
neighbour. Also test each nine separately as missing if its own link
after losing v admits a cut with at most one uncut edge. This last
bit is supplied by the reverse incidence. If Z is any such forced
set of z positions, let r be the number omitted from U. Necessarily

    z+r ≤ omission limit,
    Σ over i in Z of (d_Q(i)−1−deg_S(i)) + [r=1] ≤ W + rz.

The sum counts contacts into U, of which at most rz miss the retained
vertices. Each vertex of U has a neighbour in U or it could copy the
spokes of v on restoration. Hence if r = 1 at least one more edge
is lost. Retained vertices have degree at least eight in the failure.
Larger actual omission sets in S only weaken this test on Z.

For each missing position use the largest possible r as its allowance,
minimised across the relevant tests. At the reverse root compute how
many neighbours in U would necessarily be omitted after losing this
position, starting with eights and closing through nines. Match both
inequalities between needs and allowances, the two root degrees, the
two cut bits and the common-neighbour counts by class under reversal.
Reject unsupported rows synchronously until stable. Every actual pair
continues to support itself. Also use the singleton version of
[Pair](Pair.md) for each light-to-heavy edge. At a heavy centre of
degree D, prescribing all link edges away from one light position blue
forces at most 14−D omissions outside its closed neighbourhood. Use
D ≥ 10 for a large centre. This follows from the same independent-spoke
extension and the ten-position lemma.

The raw oriented key is M, zero-based seed index and f as a bit set.
At a position let p count common neighbours, j the heavy common
neighbours and k the large common neighbours. The stored incidence
is 1000c + 100p + 10j + k where c is 0,1,2 for light, nine and large.
The sorted list with M and root degree is its signature. The j in a
link is unrelated to the greedy length in a reduced record.

| M | Raw orientations after matching | Raw signatures | Final signatures |
|---:|---:|---:|---:|
|112|70,727|20,570|20,570|
|113|70,727|20,570|15,453|
|114|91,385|28,231|25,845|
|115|92,446|28,541|26,155|
|116|123,972|40,977|40,977|

The new [mixed recolouring](PairColour.md) at a nine projects the
legal colour families of a neighbouring eight and nine onto their
common positions. Both families must agree on the shared group and
admit the original full strings. Recompute blocked words and apply
the omission limits. In particular at 113 a nine without a large
neighbour can see only three lights. [Paired omissions](Pair.md)
couple two light endpoints at every common centre and give five
direct population contradictions.

## Large links and integer prices

Use the enumeration of [TenPrice](../../../order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30/TenPrice.md),
extending the outer loop through order twelve. Complete each link to a
maximal triangle-free graph and delete edges. A failed degree or cut
test cannot be repaired by further deletion. The resulting catalogue
has 882, 14,002 and 278,316 links at degrees ten, eleven and twelve.

[Large.cpp](Large.cpp) tries each heavy subset H of a link, including
every position of codegree greater than four. Each light position needs
a reverse offer with the same p,j at an eight. A heavy position without
a reverse nine offer must be large. Use the raw offers before mixed
recolouring. The checker verifies that the offers used at 112 also cover
113 and those at 114 cover 115. Discarding the identity of forced large
positions after counting them only relaxes the test. The preliminary
excess bound at twelve is six, then the final checker uses four.

[Verify.py](Verify.py) retains the root degree, three neighbour counts,
a list of signed fees and the link edge count t. Try all numbers of
large positions from the forced count through the available heavy
count subject to the local cap. For each population reserve the root
and check neighbourhood size by class. Take the cheapest possible
large neighbours in order ten, eleven, twelve. This minimises every
left side in the refined [neighbour tests](Exterior.md), including the
number above ten and the additional number above eleven. Merge identical
rows before these tests, keeping the largest t. The triangle rate is
nonnegative. The numbers of distinct columns are 5,059, 4,738, 20,337,
20,337 and 78,972.

In a price row the first five integers give p₈ through p₁₂ and the
sixth is the nonnegative rate r. Each remaining key:value is an integer
price on the following features. Missing keys have price zero.

* A mixed eight-nine edge uses key 100p+10j+k with coefficient +1 at
  the eight and −1 at the nine.
* An eight-large edge uses 1000+10p+j and a nine-large edge uses 2000,
  with +1 at the small end and −1 at the large end.
* Key 3000 has nonnegative price b and the local coefficient in
  [Sparse](Sparse.md). Its total is at least 2(24−M+8n₈).

Every applicable row at degree d has p_d + rt + priced features ≤ 0.
Every real edge cancels in the first two features. Summation would give

    Σ n_d p_d + 3(M+1)r + 2(24−M+8n₈)b ≤ 0.

The stored vectors give strictly positive values instead. Floating
linear programming was used for discovery only. All signs, bounds
and local inequalities are checked again by integer arithmetic.
The reason open means only that the listed exclusions were not applied.

## Without exterior bounds

At 112 and 113 rerun [Links.cpp](Links.cpp) with the free option,
using only W ≥ 0 in place of the order-67 cap. The path bounds in
[Path26](Path26.md) apply through maximum degree thirteen. The
singleton star leaves a prescribed set of size at most twelve, within
[Local](../round3/Local.md). These tests use no host comparison.
The free run retains 70,734 and 73,443 orientations. The lights are
triangle-free with at most three light neighbours at each light. Thus
[Sparse](Sparse.md) requires at most thirteen lights.

Write a,b,K for the counts of eights, nines and large vertices in
this paragraph. Their large degree sum L = 2M−8a−9b lies between
10K and 13K. In particular K ≤ a−(26−h) ≤ 5. [Floor.py](Floor.py)
checks inclusion of **every free orientation with at most five large
positions** in the ordinary orientation list. Hence the latter is a
valid input superset for the mixed recolouring and two-ended tests
even without ambient hypotheses. This inclusion is checked after
stabilisation so no discarded reverse offer is implicitly assumed.

[Floor.csv](Floor.csv) exhausts all 22 remaining (M,a,b,K) cells.
For 19 cells the integer price adds p₈ or p₉ at each small vertex
and the signed eight-nine fees in the header as above. At either
small degree the sum is at most r times the number of large neighbours.
Testing uses only availability of nines and large positions. Thus
a p₈ + b p₉ ≤ rL, contradicted by the positive gap in each row.
Two cells have all large degrees ten and fail by [Pair](Pair.md).
The last cell has 13 eights, 8 nines and 5 tens. Reuse its price
from Populations.csv, now checking all heavy masks on all 882 ten-links
directly, with no neighbour-excess bound. Force large positions by
missing nine offers and try every possible large count. Both rates
for triangles and the sparse term are zero here. This proves the
individual theorem throughout maximum degree thirteen.

## Union and record transfer

Use the definition of the critical union R in
[Selection](../../simultaneous_selection/Selection.md). As shown in
[Overlap](Overlap.md), a 25-witness has at least 109 edges and any
remaining active vertex needs at least eight distinct R-edges outside
that witness. Thus 104+E/2 ≥ 117. The split E < 26 alone deletes
nothing. The stronger extra vertex lemma rules out that configuration
even above the split, including when two different 25-witnesses
overlap. It uses a prescribed exterior comparison including the
edges at a distinguished low. The order floor from RoundTwo now
forces every witness to span. Every single active deletion kills all
witnesses, hence j = 1. Only after this step use the reduced ledger.

On this common support we have h ≤ E ≤ e. Write M_R = 104+E/2.
At E = 20 every witness exhausts R, so there is a unique 114-edge
witness. Only e = E identifies R with the induced marked edge set.
Otherwise (e−E)/2 further marked edges can occur on A. At larger E
a union of several proper witnesses remains possible.

[Union.csv](Union.csv) is keyed by M_R, E and the five degree counts
**in R**. For each population [Join.py](Join.py) labels the vertices
by those degrees. For a proper witness try every omission of one or
two distinct potential edges lowering the degrees to an open witness
population. This covers sizes through M_R = 116 by the new floor.
No edge touching a union eight can be omitted. Allow even pairs that
might not be present in a common R. Column sizes_below lists the
smaller M with any such choice. An edge in every omission could not
belong to the union. Thus proper requires a nonempty family of choices
with empty intersection. Column single tests an allowed witness on all
edges, and keep takes the logical OR. This necessary test extends the
[earlier transfer](../round4/Transfer.md) using the new support theorem.

| E | M_R | Before | Single | Proper union possible in test | Either |
|---:|---:|---:|---:|---:|---:|
|16|112|64|0|0|0|
|18|113|84|0|0|0|
|20|114|108|22|0|22|
|22|115|136|48|45|49|
|24|116|169|104|82|108|

Join [Records.csv](Records.csv) to the order-26 subset of
[Reduced.csv.gz](../../integration/round4/Reduced.csv.gz) on the
entire key **(H,a,E,D,e,j)**. Keep other supports unchanged. The file
preserves Xmin, Xmax and near verbatim. The historical near field has
bit X−67 for X from 67 to 80. It is not a full mask. No holes are
filled. The structural test preserves every refined value on a kept
row and deletes all refinements on a rejected row. The column
union_populations counts outer possibilities at that E before testing
j. It is blank above 24, where we apply only the spanning rule.

[Summary.csv](Summary.csv) checks every (H,a,E) count against
[Groups4.csv](../../integration/round4/Groups4.csv). Of 4,882 records
below 26, 2,357 fail the floor and 581 more fail j = 1. Of the other
1,598, 808 fail j = 1. The 1,208 distinct (H,a,E,D) states fall to 782.

| H | Records in | Floor | Spanning | Records out |
|---:|---:|---:|---:|---:|
|34|84|83|0|1|
|35|238|138|31|69|
|36|431|188|79|164|
|37|599|234|123|242|
|38|772|285|163|324|
|39|1,094|373|244|477|
|40|1,457|475|332|650|
|41|1,805|581|417|807|
|Total|6,480|2,357|1,389|2,734|

The sole remaining reduced H = 34 key on this support is
(34,26,20,32,20,1), X = 91. Separately, in the original H₀ = 33
[paired transport catalogue](../../integration/round3/v3/Paired3.csv.gz)
check the two successor keys with j = 1 as in
[Projection](../../integration/round4/Projection.py). All 3,140 routes
with a = 26 have E = 16 or 18, so both successors fail. This removes
the twelve original IDs in [Origins26.csv](Origins26.csv), leaving
50,720 of 53,860 routes and 80 of 92 IDs under this test alone.
Join on origin id, or use a = 26 directly on this pinned transport file.
All other routes and joint masks are untouched. Intersect overlapping
streams on keys before counting. Neither endpoint is thereby closed.

## What remains and how to check it

[Residual.py](Residual.py) gives an integral aggregate at the first
open population, six eights and twenty nines at M = 114. Its four
signatures are in the filtered output. It balances all mixed labels,
has even like-degree label counts, 116 triangles by incidence sum
and 44 all-heavy triangles by the same count. It has no light-light edges.
This illustrates why simple integrality and these price constraints
do not suffice. The signatures still have to be identified on one
simple graph, with consistent third vertices and colour requirements.
There is no claimed graph or counterexample.

From the repository root run with Python 3.11+, GNU C++17 and assertions enabled.

```sh
cd order67_unified_interval
bash critical_transfer/round5/replay.sh
```

The replay checks [Inputs.sha256](Inputs.sha256), regenerates the
catalogues and mixed pair test, checks the integer certificates and
compares all four transfer outputs byte for byte. It uses temporary
storage outside the checkout. No LP library is required. All exclusions
are conditional on the historical mathematical and computer-assisted
lemmas linked here and in the individual proof notes. Earlier Lean
arithmetic and restoration interfaces are catalogued in Dependencies.
This round contributes no new Lean theorems. No timeout is used to
exclude a population.
