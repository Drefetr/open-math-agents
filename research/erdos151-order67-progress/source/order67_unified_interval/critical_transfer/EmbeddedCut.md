# Marked crossings out of an order-24 core

Assume the hypotheses of [Frontier](Frontier.md). Use the order-24 support theorem of [Boundary24](../inactive_recurrence/Boundary24.md) and the private caps in [Coverage](../inactive_recurrence/Coverage.md). All quantities below use one host with its own inherited labels. For the case of ten additional active vertices use the combined reduced-host bound at 33 highs.

Let C be the support of Q, let J=G[C] include **all** ambient edges, and let A be the support of the critical edge union R. Put S=A∖C, s=|S|. Write B=2|E(J)|−192, f for the number of tens in J, and b₀ for its number of bare edges. The degrees of J are 8,9,10 with counts 24−B+f, B−2f, f. Thus B is 20,22 or 24, f≥1, and b₀≤2. Write u for the sum of 13−deg_G over C. For y outside C let j(y) count its marked contacts in C and c=Σj(y). This counts **all** marked crossings of C, including any that belong to R.

**If s>0 then J has at most 107 edges.** In particular an embedded 108-edge Q must be the entire critical union. This result applies for s≤9 without using any integration ceiling. At s=10 the high count must be 33, where E≤24 from the combined inputs already contradicts E≥20+80−2⌊100/3⌋. The reduction preserves A and R. For the 108-edge Q conclusion the edges of Q already fill J, so the conclusion transfers to the original host.

**If Q itself has 108 edges**, then s=0, J=R=Q, E=e=24, u≤1, c≤14 and D≤38. Every exterior vertex has at most six marked contacts in C. If u=1 then c=0 in the reduced host. More generally, whenever s=0 and J has 108 edges, D≤39. The estimates constrain actual crossings even when the exterior contains inactive lows.

## 1. Two simultaneous charges on the additional support

Let w be the number of R-edges internal to C outside Q, h the degree excess over eight summed in R over S, t the number of R-edges between S and C and g the number of edges of R[S]. Then

    t = 8s−2g+h,        E = E_Q+2w+t+h,        D ≥ e ≥ E.

For i in S each R-neighbour in C is a marked contact, so j(i)≥8−deg_{R[S]}(i)≥9−s and Σ_S j≥t. The following are separate necessary bounds. The first two columns of bounds are minima in a local relaxation. The last column bounds f only when J has 107 edges. It incorporates the older s=2 exclusion from [Overlap](../inactive_recurrence/Overlap.md).

| s | t+h at least | t at least | 107-edge J |
|---:|---:|---:|---:|
|1|8|8|f≤11|
|2|14|14|excluded by Overlap|
|3|18|18|f≤11|
|4|24|23|f≤8|
|5|26|25|f≤6|
|6|28|26|f≤5|
|7|28|27|f≤5|
|8|30|26|f≤8|
|9|28|23|f≤11|

To justify the first two bounds, mark exactly those vertices of R[S] with degree **in R** equal to eight as light. Any critical witness containing one includes its whole R-star by minimum degree. Thus all vertices of a connected component of the light subgraph and all their incident R-edges are in one witness. In particular an edge between two lights has at most three common neighbours in S and at most one common light neighbour by the two-endpoint and no-all-light-diamond results of the [45-high proof](../../order67_exchange45/Order67Exclude45.md).

At each light x, embed its S-neighbours in one of the seven critical eight-links (the initial rows of links19.txt). Every nonedge of R[S] between these neighbours stays absent. Each edge touching a light must be present in this link. For edges with both ends heavy, allow either choice. Positions occupied by lights have link degree at most three. These are restrictions inside a single witness, regardless of which other edges of R belong to it.

For each heavy vertex y in S, start its contribution to h at one. If its light neighbours contain a complete bipartite graph with two nonempty sides and z≥7 vertices, require a contribution at least z−5. Indeed the z vertices are connected by light edges, so some witness contains the whole bipartite graph and its spokes to y. In that triangle-free link, any additional position sees at most one side of the bipartite graph. With at most two further positions there would be a bipartition leaving at most one uncut edge, impossible by the critical link condition. Thus the witness degree at y is at least z+3.

The enumeration in embeddedCut.cpp generates sorted degree lists of K₄-free graphs on S and fills their upper triangles one row at a time. A row is completed to its exact degree with positions of spare capacity, testing for a four-clique at the last edge. A future position must have enough remaining slots. Among consecutive vertices with equal prescribed degrees and identical earlier columns take neighbours first. A lexicographically greatest upper triangular word satisfies this condition by interchanging the two labels. Every light mask of a given size is tested unless 8s−2g plus the number of heavies, or plus twice that number, already cannot improve either corresponding bound. The same pruning uses h≥0 before placing edges. The complete bipartite test tries every subset, and the link embeddings try all injections.

For the 108-edge exclusion alone there is a shorter independent substitute. If H₀ vertices of S are heavy and l=s−H₀, then

    g ≤ min(⌊s²/3⌋, H₀ l + ⌊H₀²/3⌋ + F(l)),
    F(l) = max(⌊l²/4⌋, l+F(l−3)) for l≥3,     F(0,1,2) = 0,0,1.

Apply Mantel if the lights are triangle-free. Otherwise deleting a triangle loses at most l edges because any other light sees at most one member. Using h≥H₀ gives t≥8,14,18,23,25,26,26,24,20 for s=1 through 9. This is enough below.

## 2. Prices for marked contacts

For safe anchor sets inside C use the notation of Coverage. The quantity

    X = U w₂ + V(c_S−2m_S/5)

uses the sum of multiplicities capped at two, distinct exterior contacts, and the number hit once by a marked incidence. For d=8,9,10 anchors let L_d be the lower bound from minimising U max(q,2q−P_cap)+Vq. The private caps for increasing q from 26,30,35 are respectively (21,27), (18,26,30), (24,30,33,35), followed by d min(5,14−d). These apply with the 43 exterior vertices outside C regardless of their active status. They use the triangle-free comparison there, since at most ten are lows. The contact and private selection argument only uses the eight internal neighbours at each anchor and these exterior comparisons.

| Price | U | V | (L₈,L₉,L₁₀) | (p₈,p₉,p₁₀) | r | λ |
|---|---:|---:|---|---|---:|---:|
|1|10|10|540,660,780|33,40,40|60|10|
|2|20|80|2700,3200,3720|80,105,160|160|0|
|3|20|80|2700,3200,3720|75,110,160|160|0|
|4|20|80|2700,3200,3720|96,121,176|192|0|

For any one price use its function F(j) in the first four records of embeddedCut.py. In particular price 1 has

    F(0,…,13) = (0,17,28,34,65,82,102,229,356,483,610,737,864,991).

Write d_x for the degree of x in J and put a_d=(U+V)d−p_d. Then

    Σ_{y outside C} F(j(y)) + Σ_{x in C} a_{d_x}(13−deg_G(x))
       ≤ 43r + 4λ [b₀=2] + Σ_{x in C} ((13−d_x)a_{d_x}−L_{d_x}).       (1)

Here the unit of each charge is the integer unit in the table. Price 1 in particular gives

    Σ F(j(y)) + 127u ≤ 4860−195B−5f + 40[b₀=2].                      (2)

For the proof fix y with k contacts in C and j marked among them. Let P be the sum of their inner degrees, W the size of the union of their inner neighbourhoods, T the sum of hit multiplicities above two (positive parts), and M the number of singleton hits through a marked contact. In Σ over x of X(N_J(x)), the contribution at y is

    (U+V)P − V(P−W) − UT − 2VM/5.

Allow payments as in Boundary24. Among contacts x,z at y, if nonadjacent in J with at most one common neighbour there, neither has degree ten. Indeed at a ten even the ambient inner neighbourhood cannot be enlarged by a nonneighbour to a triangle-free eleven-set of Q. Enlargement of N_J(x) by z is safe unless z has a bare edge to the unique common neighbour. If possible, it costs at most (U+V)(13−d_z) in X. Hence at incidence yx we can pay up to

    max(0, floor((L_{d_x+1}−L_{d_x}−(U+V)(13−d_z))/(13−d_x))).

Take the largest allowed payment at each incidence. Over all y these payments are covered by the excess of X above the root floors since a root x has at most 13−d_x exterior contacts. If both enlargements fail, the partners are nines with bare edges to the same vertex. There are at most two bare edges in J. Thus at most one such unordered pair exists and it occurs at most four times. Write Z for the count of such pairs at y.

The local certificate checks

    V(P−W) + UT + 2VM/5 + payments + λZ ≥ Σ_contacts p_d − r + F(j).

Indeed W≤24−k+j since a bare contact is isolated among the contacts. For loss P−W use at least max(0,P−24+k−j), with T≥max(0,P−2W) and M at least the sum of the j smallest degrees minus twice the loss, truncated below at zero. The combined bound is nondecreasing in the loss. This suffices except at pairs and triples.

For these, enumerate the common triple region t (zero at pairs) and the regions in exactly two neighbourhoods. Their sum plus 2t equals P−W and T=t. Each singleton region is now determined. Try every marked subset and all possible blocked directions. A blocked partner needs degree nine and exactly one common neighbour. If t=0 two blockages at the same nine would need distinct bare edges, impossible. Two marked contacts may also be adjacent, in which case allow zero payments. An adjacent pair must have both contacts marked. Cases whose loss alone pays the target are omitted. This covers all actual incidences. Summing the local certificate and cancelling payments against the available excess proves (1).

## 3. Exclusions and boundary accounting

At B=24 the right side of (2) is at most 215. For s=1,2,3 each additional active vertex has j≥9−s, so the minimum costs are respectively 356,458,306. For 4≤s≤9 use 3F(j)≥34j and t≥20 from the short light-diamond calculation. Then the cost is at least 227. This excludes J of size 108 whenever S is nonempty. For B=22 there is at most one extra ambient edge and no two-way failure. The Python checker minimises the cost for each price by adding s entries with j≥9−s and sum at least the tabulated t bound. Comparing against (1) gives the final column.

For integration, the exact marked and bare boundary identities at C are

    D_C = Σ_C(5−b) = B−2b₀+c+u,       bare crossings = 120−B−u−c.
    D = D_C + Σ_S(5−b) ≥ D_C+h,        c ≥ t.

When a=24, D_C=D. At B=24 inequality (2) implies u≤1 and c+u≤⌊3(180−5f+40[b₀=2])/34⌋, giving D≤39 in either case. When Q has 108 edges, b₀=0 and f≥4, so c+u≤14 and D≤38. Also F(7)>160, and u=1 leaves at most 33 units, allowing at most two marked crossings. The reduced crossing condition c=0 or c≥5 from the [integration proof](../integration/Proof.md) then forces c=0. These are necessary bounds. The local minima neither establish compatible witnesses nor supply an unconditional order-25 theorem.

### Replay

Run with assertions enabled from the critical transfer directory. The price verifier uses only the Python standard library and integer arithmetic. Neither check uses an optimiser. The seven eight-link inputs inherit the critical-link tests of the earlier order-45 work.

    d=$(mktemp -d)
    g++ -std=c++17 -O3 embeddedCut.cpp -o "$d/cut"
    "$d/cut" < links19.txt > "$d/cut.out"
    python3 -B embeddedCut.py "$d/cut.out"
