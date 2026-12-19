# Opposite large degrees at light vertices

Use the embedded order-25 witness Q and hypotheses of [Local](../round3/Local.md). Assume M ≤ 110, so the degree excess over eight is at most 20. All links, degrees and adjacency tests in this note belong to Q. A light vertex has degree eight, a heavy vertex degree at least nine and a large vertex degree at least ten.

Consider an edge xv from a light vertex x to a large vertex v of degree D. Let p be its codegree, j the number of heavy common neighbours and b the number of large neighbours of x outside the closed neighbourhood of v. The new restrictions are as follows.

| (p,j) | D = 10 | D = 11 or 12 |
|---|---|---|
| (2,0) | impossible | b ≥ 2 |
| (2,1) | b ≥ 1 | b ≥ 1 |
| (4,0) or (4,1) | impossible | impossible |
| (4,2) | impossible | b ≥ 1 |
| (4,3) | b ≥ 1 | b ≥ 1 |

In particular the (4,0) term p of the old [population calculation](../round3/Cascade.md) can be set to zero at every vertex. Here p in the table denotes codegree only.

## A simultaneous omission rule

Put S = N(v) and let U be the 24−D remaining vertices other than v. We can omit a set Z of light positions of S if it is independent, or if it is contained in a closed star of the link on S. Specifically, prescribe every edge on X = S minus Z blue. Any good colouring of Q−v satisfying this prescription would extend across v.

* For independent Z make its spokes blue and all other spokes red.
* For Z in the closed star at y make the spokes into the open link neighbourhood of y blue, all others red. The blue positions are independent by triangle-freeness of the link. The only possible red position in Z is y, and every link neighbour of y has a blue spoke. Thus every link edge between red positions is prescribed blue.

Choose an inclusion-minimal failure outside X in Q−v. Every retained unprescribed vertex has degree at least eight there by [the restoration argument](../RoundTwo.md). Each vertex of Z lost v and so must be absent. The unprescribed part lies in U. It has at least eleven vertices by the ten-position extension in [Local](../round3/Local.md), since X is triangle-free of order at most twelve. Thus **at most 13−D vertices of U can be absent**. For example at D = 12 at most one light vertex of U sees a light position in S. Otherwise take the two light contacts in S, using just one if equal. Every pair of positions is independent or contained in a closed star. Omitting them forces both light vertices in U to be absent.

The calculation below needs just Z = {x}. Write Bₓ(v) for the neighbours of x in U. These are the positions of the link at x outside the closed link neighbourhood of v. Each has already lost x. Within Bₓ(v) start by omitting every eight. Repeatedly omit a position of degree d when at least d−8 neighbours in this region have been omitted. Counting x it loses at least d−7 neighbours, so cannot be retained. The resulting set has size at most 13−D. This test uses the actual degrees of tens, elevens and twelves.

## Coupling to the path tests

The input from [Seeds.py](../round3/Seeds.py) retains the marked heavy positions m in an eight-link, mandatory large positions and every recorded prescribed path. The triangle, two-star recolouring, opposite endpoint and path arguments giving these necessary conditions are imported from [Cascade](../round3/Cascade.md) and its cited dependencies. A path is used when prescribing its two edges one colour cannot be extended to Q−x. The marker f ranges over all nonempty subsets of m containing the mandatory large positions. Assign each member of f degree ten, eleven or twelve. The remaining members of m have degree nine. The degree ceiling and the sum bound

    s = Σ over neighbours of x of (d−8) ≤ 14

follow from [Local](../round3/Local.md). In fact the eight neighbours together have at most 40−s exterior contacts and need at least 26 after clipping.

For each prescribed path at x, omit positions outside the path by the same peeling rule, this time in the entire link outside the three path vertices. Let z count the resulting omissions. By [Path19](../round3/Path19.md) at most four vertices besides x are absent in a minimal induced failure. Thus z ≤ 4. Write R for the nonneighbours of x other than itself, and r for the number of omissions in R. There are

    cost = Σ over peeled positions i of (d(i)−1−degree in the link at x)

edges from these positions to R. At most rz end at omitted vertices. Each vertex of R sees at least one vertex of R, or in a good colouring with that vertex deleted it could copy the spokes of x on restoration. Hence at least max(0,r−2⌊r²/3⌋) edges of R cross from omitted to retained vertices by the K₄-free edge bound. All the counted losses on retained vertices use their excess above eight. The entire excess on R is at most 20−s. Consequently

    cost ≤ 20−s + max over 0 ≤ r ≤ 4−z of (rz − max(0,r−2⌊r²/3⌋)).

Both this test and the singleton test may first use the weaker peeling that never removes a large position. Every omission in that smaller set is still necessary. At this preliminary stage one may also lower s to |m|+|f|. A preliminary singleton loss of r positions restricts the corresponding degree to at most 13−r. The final enumeration recomputes both tests using the same exact degree assignment throughout the row. Each prescription can have its own minimal failure.

## Replay

Run from this directory with Python 3.11 or later and assertions enabled. Use a fresh scratch path for the seed file.

    python3 -B ../round3/Seeds.py /tmp/order25-light-seeds
    python3 -B LightStar.py /tmp/order25-light-seeds

[LightStar.py](LightStar.py) checks the input digest after newline normalisation. The 393 light seeds give 18,668 markings with a large neighbour, 7,424 passing the preliminary excess checks, 6,668 after preliminary singleton checks and 101,854 retained exact degree assignments. At codegree four the incidence counts for j from zero through four are

| D | 0 | 1 | 2 | 3 | 4 |
|---:|---:|---:|---:|---:|---:|
| 10 | 0 | 0 | 0 | 14,448 | 7,636 |
| 11 | 0 | 0 | 2,832 | 7,404 | 3,312 |
| 12 | 0 | 0 | 1,446 | 3,156 | 1,158 |

The checker asserts the restrictions in the first table and reports the minima of the large-neighbour counts in the common positions, the opposite region and their union. The minima can come from different rows. Neither the neighbour rows nor the incidence counts need be realisable.
