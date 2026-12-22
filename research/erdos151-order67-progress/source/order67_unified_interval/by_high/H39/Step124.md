# Excluding order-28 witnesses through 124 edges

In the reduced H = 39 host of [Span.md](Span.md), every individual minimal witness Q of order 28 has **at least 125 edges**. This is an integer-certificate computation outside Lean. It concerns the edges of Q. The union follows by inclusion whenever there is a spanning witness.

Run `bash replay.sh` here, or `python3 -B Steps.py CACHE 124` with an existing directory CACHE containing seeds and catalogue. The replay takes the same two input hashes and uses Python and a GNU C++17 compiler. The historical order-independent link tests, ten-position extension, 65-edge theorem and path theorem through nineteen remain imported. No strengthening of the 65-edge bound or strict triangle rank is needed.

## Cut and survival tests at the new size

Assume M ≤ 124. Use the notation of Span.md, including the exterior caps 17,17,17,16,8 for degrees 8 through 12. Its all-light argument excludes degree 13. For each start v in the neighbourhood H of x, write z for a set of positions in H missing together with x from the minimal failure. The edge-loss bound is now 59. The second test still needs at least 11 unprescribed positions out of the 27−|z| remaining vertices before enlarging the prescription. More explicitly the enlargement uses 7+w(v)−|N(v) ∩ z| positions, subtracted from 27−|z|.

Use the small-centre tests in Span.md, retaining all degree assignments. Call an incidence xy demanded if tentatively dropping y and closing the missing set violates one of the two bounds for at least one start. Thus y must survive that start. The common-remainder arguments remain valid. At degree eight when every start removes all H and the upper bound on the remaining edge count is at most 68, the 65-edge lemma gives s ≤ e(H)−5. Thus 56+s−2e(H) ≤ 51, still below the required 53. If the computed upper bound on the remaining edges is 65 and there is a closed start, the actual count must be 65.

For a demanded incidence xy, the surviving unprescribed y has a strong link after loss of x. Every common light is unprescribed and loses x, so it too disappears. In the reverse link at y, delete x and those common lights. A necessary condition is that the resulting link is strong, since a strong subgraph forces its supergraph to be strong. Call this an available supply. For y of degree nine use the additional light tests in Span.md, treating only common positions as known to be unprescribed. Match the labels on eight–nine edges as in Span.md. The supply test for large y does not close additional losses beyond the common lights, as other positions might be prescribed.

## Bounding large-root scores

Let d = 10,11,12, take a link with t edges from the catalogue, and enumerate the light mask L. Write B for the remaining positions, q = |B| and F for the positions of link degree above five. Each light must have link degree at most four and every member of F has degree at least ten in Q. A large neighbour means one of degree at least ten. The unknown number of large neighbours is at least |F|.

As in Span.md, get starts by deleting v and all lights losing neighbours, repeating until stable or the centre has fewer than eight positions. Also use failure of the cut test on the remaining link. This is legitimate for starts since the prescription then avoids H entirely.

For a start, let U be a possible set of retained positions in H. Necessarily U is contained in B and z = H minus U contains v. Put cᵢ = |N(i) ∩ z| for i in U. The weight lost in z is at least q−|U|+|F ∩ z|. Each retained i costs at least 1+max(cᵢ,[i in F]) in weight, and cᵢ ≤ 3. At d = 11 additionally charge max(cᵢ−1,0) by the refined exterior cap. Require these bounds to fit both the loss budget 59 and the relevant exterior cap. For the eleven-position test substitute the lower bound [v in B]+[v in F] for w(v).

Every such choice requires at least

    |F ∪ { i in U with cᵢ > 0 }|

large neighbours. Take the minimum separately for each start, rejecting a start with no possible choice. Let f be the maximum of those minima and |F|. Then at most j = q−f positions are nines. Require q+f to fit the cap. These tests do not assume any common choice of U. They use only a common lower bound on the number of large neighbours.

## Integer prices

Each line of Step124Price.txt gives (a,b,h,r,value). Unlisted entries have price zero. The first three values are A = 1,687,060, B₀ = 1,950,562 and C = 47,191. Start every vertex score at

    A − B₀(d−8) + C(2t−3d).

Here t is the number of edges in its link. Sum over Q to obtain

    28A − (2M−224)B₀ + 6C(T−M) ≥ 424,192.

Indeed the triangle-by-edge incidence matrix has full column rank by criticality, as in critical_transfer/round5/Rank26.md. A nonzero kernel vector has both signs in each touched triangle, so its support can be coloured by those signs after colouring the remaining proper subgraph. This gives T ≥ M.

* At an eight–nine edge with common label h from Span.md, add (0,1,h,0) at the eight and subtract it at the nine. These signed prices cancel. At that same label subtract (1,0,h,1) at the eight for demand and add it at the nine for supply. The total contribution is nonnegative.
* For an edge from degree 8+a with a in {0,1} to degree 8+b with b in {2,3,4}, subtract (a,b,0,0) at the small vertex and add it at the large one. Also subtract (a,b,0,1) for demand at the small end and add it for supply at the large end. All these prices are nonnegative. Hence these combined contributions are nonnegative.

At a large root use |L| and j as upper bounds on counts of eight and nine neighbours. The supply bounds are the number of passing positions in L and the lesser of j and the number of passing positions outside L and F. Nonnegative prices make this an upper bound on the actual score. The checker can certify a negative upper bound early by taking f = |F| or allowing every supply. The loop over retained subsets caches the admissible upper bound on q since, for fixed U, the loss and exterior lower bounds are affine in q.

Steps.py checks the price formats, signs and magnitude limits, then compares the direct integer search results to fixed totals. Signed 64-bit arithmetic suffices as each term has absolute price below 10¹², at most 12 incident edges are charged and the triangle coefficient has magnitude below 150. Every surviving score or upper bound is strictly negative. This contradicts the positive aggregate.

| Degree | Seed assignments or masks tested | Passing assignments at small roots | Maximum checked score or bound |
|---:|---:|---:|---:|
| 8 | 1,040,400 | 644,038 | −74,736 |
| 9 | 25,385,540 | 4,669,229 | −20 |
| 10 | 739,200 | | −23,614 |
| 11 | 18,925,696 | | −11,817 |
| 12 | 504,421,885 | | −35,408 |

The large-root counts include the light masks fitting the initial degree and weight requirements, including masks certified by an early negative upper bound. The maxima therefore need not be attainable. As a cross-check the same prices were checked on an independently compressed table of 382, 963 and 33 large profiles and on 47,773 and 1,158,482 packed small-star rows. The direct replay needs neither those temporary tables nor a linear optimiser.
