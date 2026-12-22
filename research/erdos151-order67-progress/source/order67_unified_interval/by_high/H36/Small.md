# H36-F20 · Orders 29, 30 and 31 require excess at least 22

Fix **one** edge-minimal noncolourable marked witness Q in the H=36 host. Drop isolates and write n for its order and F=2M−8n for its degree excess. Use the imported minimum degree eight, maximum degree thirteen and K₄-freeness throughout. The [existing bounds](../../simultaneous_selection/round5/Concurrent.md) give F≥20 at n=29,30,31. Here F=20 is impossible at each order. In particular M≥127,131,135 respectively. Apply this to the actual order of each remaining witness, including after deleting vertices while keeping inherited marks.

Run `python3 -B Check20.py` here in a full checkout, or pass the absolute path to the historical plain-text seeds file. The digest is checked in both cases. The checker uses integer arithmetic and the Python standard library. Seed regeneration uses the compiler required by [Seeds](../../critical_transfer/round3/Seeds.py). This is a conditional computer-assisted result outside Lean.

## Prescribing a path

Suppose F=20. Use the [PathRank](../../simultaneous_selection/round5/PathRank.md) seeds for a root v of degree eight or nine. For each failed path prescription on three positions of its link, **all light neighbours** (degree eight in Q) must be on this path.

Indeed take an edge-minimal failure as in PathRank, using the two prescribed edges and free edges. Let r be the number of omitted Q vertices including v, W the retained vertices outside the path, and L their excess in the failure. If a light neighbour misses the path it is omitted by the unprescribed minimum degree, so r≥2. The failure has at least 19 vertices, by [Local](../../critical_transfer/round3/Local.md). For n≥30 it has at least 20 by the PathRank pivot argument through 19. At most two vertices can have degree thirteen, since the [No13](../../simultaneous_selection/transition/No13.md) large-degree slack bound is 2596 there and 3·2596>1524·20−760·30. Thus r≤11 and r=11 needs n=31.

For each path vertex i put Kᵢ equal to its degree in the graph **induced** by Q on the retained vertices. It lies between 8−r and 12. Use the endpoint and middle degree minima 5 and 4, and the gains of PathRank. Improve its free-column estimate by including the **sum** of the path columns as in [Path26](../../critical_transfer/round5/Path26.md). If a kernel vector vanishes there, sign its nonzero entries and finish by minimality. Otherwise sign the two prescribed edges identically, choose the required polarity and colour the zero entries by criticality of Q. Every triangle touching a signed column sees both signs. This proves independence and raises the triangle count bound by one. The same local prices therefore give

    760(n−r−3)+312 ≤ 1524 L + Σ gain(Kᵢ,i),
    L ≤ 20−Δ + Σ (8−Kᵢ).

Here Δ is the excess loss on removing the omitted set from Q. At r=2 the pair (lower Δ, upper Σ(8−Kᵢ)) is covered by (14,3) or (16,6). At r=3 use (18,3), (20,6) or (22,9). These are the small omitted-set estimates of [Path20](../../critical_transfer/round4/Path20.md) since the omitted set contains v and the path lies in its link. At r=4…11 take the [drop bounds](../../active_contacts/deletion_rows.py) 24,26,28,28,28,28,26,22 with the final entry from PathRank. These apply to one witness independently of F. The exhaustive upper bound in Check20.py falls short by at least 160.

The filter retains 39 eight-seeds and 431 nine-seeds. On an edge joining a light and a heavy (degree at least nine), let p be its codegree and j its number of common heavy neighbours. At the light end the possible labels (p,j) now lie in the six columns below. Discard any nine-seed requiring another label at a light neighbour.

## Prices and large vertices

Write Z for the signed sum of prices at a vertex, positive at the light end and negative at the heavy end. The total is zero. Write D=d−8, t for link edge count and T=2t−3d. By [strict triangle rank](../../active_contacts/Rank.md), ΣT≥6 since 7·20<6n.

| Price | (2,2) | (3,0) | (3,1) | (3,2) | (3,3) | (4,4) |
|---|---:|---:|---:|---:|---:|---:|
| P0 |168|264|346|212|186|168|
| P29 |90|134|144|149|90|90|
| P30 |15|20|24|26|15|15|
| P31 |15|24|28|20|15|15|

At d≥10 let l be the number of light neighbours and q=d−l. Enumerate multisets of l labels. Require j≤q, p−j<l. The sum u of p−j is twice the edges among the light neighbours, hence even and at most 2⌊l²/4⌋. The sum c of j counts the cut inside the link, so c≤q(d−4) by the [critical link independence bound](../../critical_transfer/round4/Path20.md). Also t≤u/2+c+⌊q²/4⌋.

Use P0 at n=30,31. The local value 2167D−1380+Z−9T is nonnegative at eights and nines. The minima of the lower estimates above at degrees 10 to 13 are 150,1962,3774,5586. Yet the total is at most 2167·20−1380·30−54=1886. Thus every degree is at most ten in these two cases.

## Simultaneous closed-star omissions

At a nine x with link H suppose all neighbours have degree at most ten. Try every assignment of tens to heavy positions respecting the mandatory positions of Seeds. Follow Round 14 (critical_transfer/round14/README.md at the comparison revision) for a position v of H. Prescribe blue on Xᵥ=N(v) outside H and x. It is triangle-free with at most nine vertices. A successful colouring in Q−v would allow blue spokes from v to the common neighbours and red elsewhere. In an induced failure minimal outside Xᵥ, each retained unprescribed link is strong (at least eight positions, at least two edges uncut by every bipartition).

If H−v is not strong or v has a light neighbour in H, x must go. In the second case that neighbour already disappears with v, leaving at most seven positions. After x goes remove all light positions and v, then repeatedly any nine or ten losing at least one or two further neighbours respectively. Let C be the starts exhausting H and p=|C|. For each of these starts the same remainder R=Q−N[x] fails the corresponding prescription. If s is the sum of degree excesses over H, R has N=n−10 vertices and

    M' = 4n+10−72−s+e(H) edges.

For p>0 this is at least 65 by the prescription lemma (critical_transfer/round11/Proof.md at the comparison revision), since R is colourable without the prescription. This already suffices at n=29 whenever at most one neighbour is ten and none is larger.

At n=30,31, successively delete vertices of R of current degree ≤3 until none remain. Each deletion preserves failure **for every start**, shrinking each prescription to the surviving positions. For a prescribed vertex the other prescribed neighbours are independent in a triangle-free link of order at most three. They can be put on one side of a bipartition and its spokes made blue. Unprescribed restoration is immediate. Write q for the number deleted and L for the edges lost. Initially every R vertex has positive degree there, since otherwise its spokes could copy those of x by criticality. Thus q≤2L, and L≤min(3q,M'−65). The sum of their original R degrees is at most min(2L,L+⌊q²/3⌋). Each had at least eight Q neighbours. Counting contacts into C, the sum of surviving prescription sizes is at most

    H' = Σ_{v in C}|Xᵥ| − (p−1)q + min(2L,L+⌊q²/3⌋).

Every remaining prescription has at least three positions by colour interchange. At order N−q≤19 it needs at least four by the same path argument through 19, now with maximum degree ten and a path in the link of the start. Hence H' must cover these demands.

At least g=max(0,⌈(8(N−q)−2(M'−L))/4⌉) positions have current degree four to seven. For a fixed start all such positions outside its prescription can be deleted by unprescribed restoration. If i are deleted, at least max(2i,4i−⌊i²/3⌋) edges are lost, at most M'−L−65. Let b be the largest allowed i. Every one of the g positions misses at least p−6 starts because its current degree is at least four and Q degree at most ten. Therefore

    g max(0,p−6) ≤ pb,       p(g−b) ≤ H'.

No common deletion of these final i positions is asserted across different prescriptions.

## Contradictions

At n=29 use P29. In addition give each nine 84 per neighbour of degree ten and 168 per neighbour of degree eleven or more, with the opposite charge at that neighbour. Denote this signed adjustment by J. At a nine needing a positive adjustment, 168 suffices. If it received less, it would have at most one ten and no larger neighbour. Every such choice has a complete start with M'<65 as checked above. The large-vertex test charges all q heavy neighbours at the adverse rate. This proves 1030D−720+Z+J≥0 everywhere, impossible since 1030·20<720·29.

At n=30 use P30 and check 160D−120+Z≥0. At n=31 use P31 and check 180D−120+Z≥0. Every nine-seed violating the target is excluded by the simultaneous test for every allowed placement of tens. Both sums contradict F=20. There are 292, 9472 and 288 closed-star checks in increasing order of n. The inequalities have exact integer coefficients and require no optimisation software.
