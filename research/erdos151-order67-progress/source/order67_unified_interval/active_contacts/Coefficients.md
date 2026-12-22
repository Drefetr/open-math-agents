# Coefficients, projections and replay

Use the hypotheses and letters of [Contacts.md](Contacts.md). The checker uses a nonnegative population for each column and rows of the form sum ≥ rhs. In `system` the keys in `eq` are equalities. All deficits and prices below are in doubled contact units unless otherwise specified.

## All ordered classes

Use the five classes A (active), I (inactive low), B (mixed high), P₀ (pure six through nine) and P (pure ten through thirteen). Split P by degree as needed. They exhaust the host since d≥6. At each middle y define p_j,q_j as the numbers of bare and marked neighbours in class j and k_j as the R part of q_j. The respective sums are b,h,k. Only k_A can be positive, only at an active middle. Set

    b_ij = Σ_{y in i} p_j(y),   m_ij = Σ_{y in i} q_j(y).

Both arrays are symmetric, their diagonals are twice edge counts, and their row sums are the corresponding degree sums. Write n_i for the class size. For **every** ordered i,j, including the diagonal, set

    O_ij = n_i(n_j−[i=j]) − b_ij − m_ij,
    W_ij = Σ_y [2p_i(p_j−[i=j]) + 2q_i p_j + q_i(q_j−[i=j])].

Each triangle contributes one closure per ordering of distinct endpoints, classified by the endpoint classes. Call the resulting array T_ij. The labels of the three edges distinguish R triangles from the other AAA triangles. In the marked part of W, replacing q_i by k_i or by q_i−k_i splits the orientations by first-edge type. Split T by the same first-edge label. I_ij counts unclosed marked paths whose endpoints have no common neighbour in the middle's marked link. Let K_ij sum the excess above four after those deductions. The exact equations and an equivalent family of necessary upper tests are

    λ_ij = W_ij − T_ij − I_ij − K_ij,       0 ≤ λ_ij ≤ 4O_ij,
    Σ_{j in J} (W_ij−T_ij−I_ij) + 4Σ_{j outside J} O_ij ≥ Σ_{v in i} L(v)

for every set J of outsider classes. Here λ_ij is a sum over the actual ordered pairs. One can subtract any separately certified clipping on the raw terms. Equivalently λ_ij ≥ max(0, Σ_i L−4Σ_{l≠j}O_il). These bounds use different capacities for each ordered pair. [pairs.py](pairs.py) independently reconstructs both sides of the identity by paths and common neighbourhoods, on synthetic partitions without assuming that the test graphs are obstructions.

### Projection used in the certificates

For tractability the arithmetic keeps p=p_A, q=q_A, k, and t_z equal to the number of bare neighbours of degree z for z=10,…,13. The sum t of the t_z is ≤b−p. The associated equations are `spokes, marked, mass, reach, sym` and their sums. The only products involving t_z have the other factor fixed by the vertex type (d,b,k,p,q). Hence a type can be a convex combination of the zero vector and the four vectors assigning all b−p slots to one z. This representation allows fractional counts even though a physical graph could only give integral incidences. The `target` field chooses the vector. For a pure root 2Σ(b(y)−1) over its neighbours is at most 24b−16p, giving the local profile filter.

The four coefficients aa,ao,oa,oo implement the path formula for the partition A,O. The term −3k in aa precharges 6m_R. The remaining closures in the four directions are as follows.

| Triangle type | AA | AO | OA | OO |
|---|---:|---:|---:|---:|
| AAA beyond the precharge | 6 | 0 | 0 | 0 |
| AAO | 2 | 2 | 2 | 0 |
| AOO | 0 | 2 | 2 | 2 |
| OOO | 0 | 0 | 0 | 6 |

For AOO the two O endpoints admit **two** OO orientations. The other four orientations split equally between AO and OA.

The `active` and `other` rows use these directions separately or together. For A to O, `clip` retains only K from A to P. For combined active directions `iso` retains the total I_A as well. The `angles` row is the lower bound on closures plus I_A in (2). The other tests may discard either loss. The T-suffixed variants remove P as an outsider class for actives, replacing raw by capacity, or remove P as a root class on O, subtracting its raw terms, capacities and floors. In particular there is no closure on paths starting or ending in P.

## Pure direction and its reverse

At x in P let N=N(x), z=b(x), p=p(x). For sums over y in N write

    S_b = Σ (b(y)−1),    S_p = Σ p(y),    S_q = Σ q(y),    J = Σ_{y in A∩N} p(y).

The raw amounts P→A, P→O and A→P in this order are 2S_p, 2(S_b−S_p), 2(S_p+S_q). Let K_x be clipping in the last direction. The first two raw amounts separately cover the root floor less the complementary capacity, and together cover the floor. This gives `raw, toAct, toOther` and the large-class sums. The pure low-neighbour caps 7,6,5 at ten through twelve are the anchor bounds of the earlier contact research, including [twelve](../../Order67G11AnchorTwelve.lean). The [thirteen argument](../pure_neighbourhoods/AnchorDemand.md) gives a cap of four and S_b≥99+γ_p since p is at most the number of low anchors. This raw bound does not replace the cap-two demand of 93 in half units.

The `floor` and `budget` functions use the two simultaneous [pure-root contact floors](../../Order67G11TwentyFive.md). The high-neighbour count is ≤z−p. As active outsiders are low, the sum over them of the deficits (2−B)₊ is at most

    β = min(a−p+r_z, 2(66−z) − (floor + bonus)/2),

where r_z is 17,8,3,0. The bonus is two at z=12, at z=11 with p≥5 and at z=10 with 4≤p≤5, zero elsewhere. These are exactly the guaranteed improvements for λ+σ after using the guaranteed λ floor. The other term counts at most r_z zero-contact outsiders by [PureClipping.md](PureClipping.md). Thus S_p≥2(a−p)−β. The part of S_q escaping clipping is at most β. Counting singleton positions also bounds it by 2r_z+Σ min(14−z,p(y)). For ζ=min(β,δ) the refined argument bounds it by ζ+J. In particular K_x/2 is at least every entry in

    0,   S_p+S_q−2(a−p),   S_q−β,   S_q−2r_z−Σ min(14−z,p(y)),
    S_q−ζ−J,   (8p−ζ)₊−J,   (8p−β)₊.

The additional `singleAct` test follows because every nonzero B contributes at least two to the sum of bare multiplicities plus the number of private users. Singleton users at the same position are independent and fit with N minus that position, hence there are at most 14−z of them. The weaker aggregate `clipZero` uses p(y) at active positions and min(4,p(y)) elsewhere.

The `paid` and `anglePaid` tests use the summed exceptional payment at degree twelve. The `lift` variants instead use 8p+Σ_{A∩N}(q(y)−8)−ζ−J and keep the unspent internal loss. The `pure` price rows use the three multiset prices with the unused local slack restored. The `uniform` row uses S₂+6ρ≥6. Neither a multiset price nor a summed exceptional payment is asserted as an individual lower bound for K_x.

## Triangles and crossing columns

Write o for the number of marked OO edges. Choose ρ₀≤ρ as explained below. The variable U in the code is J+ρ−ρ₀, and X,Y,Z in the auxiliary columns are X₁,Y,Z of Contacts.md. In particular X in an **objective** is always the pure excess. Deleted rank surplus is priced separately. The rows for all nonempty selections among the three disjoint groups of extra columns are

    U+X₁ ≥ i,      X₁+Y ≥ c,      Y+Z ≥ o,
    U+X₁+Y ≥ i+c,      X₁+Y+Z ≥ c+o,      U+X₁+Y+Z ≥ i+c+o.

The missing pair without crossing columns follows by summing the disjoint supports. All these hold already with J for U. Use full rank restricted to the selected columns. Padding by ρ−ρ₀ is only a relaxation.

At a vertex let g be its marked crossing degree in this paragraph. Write d_A,d_O for the numbers on the two sides with 1≤g≤4. Project the AOO triangle rows on crossing columns. At a fixed A vertex the projected rows form the unsigned incidence matrix of a triangle-free graph on g positions. Its rank is at most g−1 for 1≤g≤4. Hence the sum of their ranks is at most c−d_A. Crossing columns alone imply X₁≥d_A. Adding the i columns gives U+X₁≥i+d_A. The reverse gives Y≥d_O and Y+Z≥o+d_O. These are `needX, needY, needUX, needYZ`.

The count X₁ is bounded by the sum on O of floor(g²/4) by Mantel. At h=5 use the induced C₅ bound (g−1)₊+[g=5]. Similarly for Y on A. At the other two corners of an AAO triangle the link edge crosses the split of the link. An active link includes at least ten edges in a witness by the eight- and nine-link tests and minimum link degree two at larger orders, as in [Boundary](../../order67_lower33/Boundary.md). Thus

    2X₁ ≤ Σ_A min(q(h−q), T(h)−10),    2Y ≤ Σ_O q(h−q),

where T(h)=floor((h−1)²/4)+1 is the nonbipartite triangle-free edge bound. It follows by splitting off a shortest odd cycle, to which any outside vertex has at most two edges, and applying Mantel to the rest. The maximum occurs at length five. The link maximum degree is ≤h−3, since otherwise a neighbourhood and its complement give a bipartition. Summing T(h) over A or O, counting the three corners in their classes, gives `tA,tO`. Summing crossing codegrees over their two ends gives 4(X₁+Y). At a vertex these codegrees sum to at most min(g(h−3),2T(h)−h+g) since every other position has degree at least one. This yields `tCross`.

### Very small marked cuts

The graph on crossing edges joining two in a triangle has incidence matrix of full column rank by projection onto the crossings. Every component is nonbipartite. A triangle there would be a three-edge star completed to a K₄. Thus c=0 or c≥5. Summing degrees gives `cWeak`. Every crossing has a partner at one end, giving `star`.

When c=5 the graph is a five-cycle. Between consecutive spokes one endpoint changes. If both sides change they do so twice and three times. The three changes form a triangle, two of them consecutive cyclically with the same opposite endpoint, giving a K₄. Thus the five form a star. If centred in A, no AAO triangle exists. All marked edges meeting O can then be signed by colouring that subgraph, since all triangles touching its edges are internal to it and it contains no minimal core. This is forbidden. For a centre in O, no AOO triangle exists, so the OO edges alone could be signed if any existed. Thus just one vertex in O has positive marked degree. At c=0 none has positive marked degree by the same argument. Each inactive low must have positive marked degree since d≥6. This proves the `boundary` thresholds 0,5,6 at zero, one and at least two inactive lows and the weaker `component` row.

## Peeling and additional small-link projections

The original fives are mutually nonadjacent. Two adjacent C₅ stars would have nine columns on only eight rows. Removing a five deletes its invertible five-row block, retaining rank on the other edges. No R edge is removed. Any positive degree remaining must be ≥5. In particular a surviving positive vertex cannot become isolated in a single step. The original fives removed together require five edges each into the remaining population, giving `five`. Repeating, use g=5 for removed vertices and final degree otherwise. The final count is

    Σ(h−g−5[g=5]) = 0.

The g columns sum to the actual multiplicity of each (h,k). For a set S of surviving vertices and t the link edge count, full rank on columns touching S gives

    Σ_S(2t−3g) + Σ_cross(2 codegree−3) ≥ 0.

Indeed a triangle touching S is counted at least three times in the sum of link sizes and crossing codegrees. Taking the original marked degrees 5–7 gives `small`. For `link` take the surviving inactive vertices of degrees 6 through m. Price each crossing by λ at the far endpoint with at most g−k available. At a member with j crossing edges bound the sum of their codegrees as for tCross. This gives exactly the maximisation in `peel`. At g=7, λ=3 the bound is one. In the presence of a degree-four position its four neighbours are independent and its two nonneighbours must be adjacent with disjoint neighbourhoods among the four, so t≤9 and there are at most two degree-fours. Without a degree-four, t≤10 suffices.

### Using differences of rows

We use [Agent 2's small-link projection](../inactive_recurrence/Rank.md), with a separate local enumeration and an application after all peeling. Let S be any set of vertices of current marked degrees 5 through 7. Write j for the number of positions outside S in a link, p₀ and p₁ for the numbers of link edges with zero and one outside endpoint, and f for the number of bipartite components on outside positions, including isolates. For an internal position y let n_y count its outside neighbours and put z=Σ_y(n_y−1)₊. Let l be the dimension on the j coordinates after enforcing opposite coordinates on outside edges and equal coordinates within each internal position's outside neighbourhood. At a vertex of degree h put

    φ=2p₀+3p₁−3(h−j)−6f,      C=−3z+6(f−l).

The columns incident to S number Σ(j+(h−j)/2). Rows meeting S once have rank Σ(j−f). Rows meeting S twice or three times number Σ(p₁/2+p₀/3). Thus Σφ≥0. Within every group of triangles on an internal edge and one external position, keep one reference and take differences from it. The Σz/2 differences are supported only on crossing columns. Together with the single-vertex rows their projections at each vertex have rank j−l, so Σ(φ+C)≥0. Therefore Σ(7φ+3C)≥0. The [local replay](projection.py) gives

    7φ+3C ≤ 9j−7P(h),     P(5)=5, P(6)=4, P(7)=1.

Every relevant link contains an induced shortest odd cycle of length five or seven. Complete all remaining pairs without introducing a triangle or isolate, and try all outside subsets. The function `dimension` propagates signs, counting one free parameter for each consistent component.

Use three choices of S. For mixed highs, crossings are bounded by their q sum plus Σ_I(h−q). For all current fives through sevens, use their q sum plus Σ over inactive vertices of degree at least eight of h−q. Finally after peeling take all surviving sixes and sevens, with at most Σ_{g≥8}(g−k) crossings. No step assumes the original and final crossing graphs agree.

## Critical and deletion inputs

The [transfer](../critical_transfer/README.md) gives minimum witness order 24. The [density result](../../order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30/TenPrice.md) gives twice the excess strictly greater than the order of every witness in this range. A spanning witness suffices for the same bound on R. For a proper witness the excess on all other live vertices is nonnegative, and at least eight edges cross the cut by the witness cut argument. Indeed a witness for an omitted vertex intersects the first since 48>34, and its cut has size at least eight. Thus E≥14+8 in this case. This argument also works on every nonempty live support below. The `light` inequality uses at most six light neighbours at an eight by the critical eight-link bound (see [Upper32](../../order67_lower33/Upper32.md) and its strict-cut inputs). Its witness contains all spokes there and at every light neighbour. The ≥9 degrees must supply at least two incidences per eight.

Set ρ₀=1 when 7E<6a, zero otherwise, by [Rank.md](Rank.md). The rows `rankStrict, strictRow` use ρ₀+U≥ρ for conditional strictness. At a=24 use the following additional [order-24 data](../critical_transfer/Frontier.md) and the [earlier ambient bound](../critical_transfer/Order24.md).

* A witness Q spans all 24, has 106–108 edges, a ten, and positive triangle surplus. The ambient support has at most 109 edges. Its degree is at most ten, since eleven neighbours containing all the Q-neighbours would form a triangle-free eleven-set of Q, leaving the centre isolated in its complement, contrary to the complementary minimum degree two test.
* Thus 20≤E≤e+2b_AA≤26 and ρ₀≥1. At E=26 use ρ₀=2. Some further witness adds edges and shares edges with Q since two disjoint sets of 106 edges would exceed the ambient bound. Use the proper-column result of Rank.md and rank on the remaining columns. The maximum number of tens of R at E=20,22,24,26 is bounded by 7,10,12,13 respectively. Start with at most 7,10,9 tens in a witness of size 106,107,108 respectively, add at most two per extra edge and also use E/2.

### Width score

For the deletion table take [UpperFloor.cpp](../../order67_lower33/UpperFloor.cpp) with the [Upper32 proof](../../order67_lower33/Upper32.md), section 1. Only its live deletion and terminal comparison are used. In particular no high-count exclusion at 32 is applied at other counts. Freeze R, keep original labels, let B consist of vertices of witnesses surviving the deletions so far, and track J=R[B]. Measure residual width using **all** undeleted vertices and edges. At every step the live order is 24–34 when nonempty, the live excess is even with strict density, and the debt uses current bare degree. Nonterminal loss of support is at most ten vertices. At a degree-eight vertex all J spokes belong to its witness. At a nine which survives losing a neighbour the eight remaining J spokes belong to a new witness. The strict cut, eight-link bounds and both simultaneous choice tests therefore have the same hypotheses as in the earlier deletion recurrence. The upper bound 54 from [PureClipping.md](PureClipping.md) is within the table range 102. Use its loss L₀ at a,E,D.

For clarity, take θ zero at 0–9 followed by 6,16,30,44. Let φ(t) average θ at the lower and upper halves of t. Use the potential

    29 Σ w − Σ φ(w−q)

where q counts surviving marked neighbours in the **initial** A, even after they leave B. At termination the two comparison degrees at a vertex sum to its remaining w. Their average penalty is at least φ(w)≥φ(w−q) by convexity. The terminal rational lower bound of UpperFloor therefore still holds. Deleting a live x removes zero penalty at x since w≤18. At each marked neighbour w and q fall together, and each bare neighbour loses at most 14 penalty. Writing y=5−b(x), u=degree in J minus eight, width falls by at least 36−4y+2u. Thus the shifted cost is at most 29(16+4y−2u)+14(5−y), exactly as in UpperFloor. The initial potential must be at least 29·1336−L₀.

One actual state column is selected with values E,D,L₀. The price proof permits convex combinations but requires the state moments to match the vertex sums. We also sum the exact [averaged deletion inequality](Deletion.md) with j=a−23. When E is fixed, `delj` adds the same inequality for every smaller j allowed by the omission table. These are independent comparisons on separate remainders.

## Integer certificates

The floating optimisation is used only to find prices. The replay reads integers and regenerates the entire column domain, including the deletion states omitted in the search by convexity. It compiles the existing C++ table and checks its output digest after normalising line endings.

For each signed minimisation objective f let S=10¹⁸. A price vector y is unrestricted on equalities and nonnegative elsewhere. With matrix M and right side b compute r=yM−Sf. In each column family bound the dot product of r with the population by its largest positive entry times the mass cap. The caps are 67 for vertices, 67 for peeling, one for the state and 50,000 for auxiliary columns. Indeed there are at most 67·78/3 triangles. The isolated paths plus clipping are bounded together by the raw 67·13·24 oriented units, with at most one additional copy of the clipping in its degree split. At fixed E the selected state has mass exactly one, so use the largest residual on that slice even when negative.

Subtract these allowances from yb, divide by S, and round up to the next allowed integer. W,E,e,B⁺ and the doubled internal edge counts are even. Signs of upper objectives are then reversed and doubled counts are converted to edges. A price vector can be used for multiple H because the high count and crossing minimum enter via b. The tables take the strongest certified result among the supplied prices. At fixed E a lower bound above 4H is recorded as 4H+1, since X≤4H. This removes that state. The profile tables intersect the X and E bounds with the surviving fixed-E results. No claim of LP optimality is needed.

## The last small-cut split

For c>0 one of these three inequalities holds simultaneously with the basic model.

    c≥9,       c−X₁≥4,       c−Y≥4.

To see this, suppose c≤8. Consider again the triangle-free conflict graph on the crossing columns. Its edges are counted by X₁+Y. If it contains a five-cycle, its five spokes have a common centre by the argument above. An edge of the opposite triangle type joins spokes with the other endpoint fixed. The original five lie at distinct such endpoints. At each endpoint receiving t further spokes, there are at most floor((t+1)²/4) opposite-type edges by triangle-freeness. Summing with at most c−5 additional spokes gives bounds 0,1,2,4 for c=5,6,7,8. Each is at most c−4.

Otherwise a shortest odd cycle has length seven and is induced. At c=7 there are just seven edges. At c=8 the last position has at most two neighbours on the cycle. Three such neighbours would cut off an odd gap of length at most three and give a shorter odd cycle. Thus there are at most nine edges. The smaller of X₁ and Y is at most three or four respectively.

This split is used only in [Cuts.json](Cuts.json), at E=14, a=25,26,27 with at least one inactive low. In these cases c>0. The verifier takes the minimum over the three alternatives at fixed H. This is needed even with full column rank because fractional triangle counts can evade the short-cycle restriction.

## Intersecting the other projection

The standalone replay ends at bounds.csv. The additional [joint.py](joint.py) audit takes only the reduced rows of [Agent 2's table](../inactive_recurrence/Projection.md), with its proof and computational inputs. It matches H and a, uses e=E+2i and reads u=Σ_A(13−d) from the slack mask, giving c=D−e−u. It intersects the ambient order-24 bound e+2b_AA≤24 and the [coverage inequalities](../inactive_recurrence/Coverage.md). The bare AA upper bound also uses 2b_AA≤5a−D. The bare AI upper bound uses (4) with the right-hand pure contributions bounded by 16H. Take separate extrema over the surviving choices. The input hashes are fixed at the 7b2ef36 checkpoint. The adjacent project proofs and their finite computations remain dependencies. No assumption on the original value of H is added.
