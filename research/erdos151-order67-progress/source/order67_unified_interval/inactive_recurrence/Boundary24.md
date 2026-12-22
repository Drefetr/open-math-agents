# At most 108 ambient edges on a 24-vertex critical support

Let G be a K₄-free graph on 67 vertices without a safe fourteen-set. Use the inherited bare and marked edges of G. Suppose 33 ≤ H ≤ 43. Let C be the support of an edge-minimal noncolourable marked subgraph Q of order 24. Let J = G[C], including **all** its edges.

**Theorem.** The maximum degree of J is at most ten and J has at most 108 edges. This also holds if some vertices outside C belong to other critical subgraphs. In particular when the active union R has order 24, its excess E is at most 24, and at most (24−E)/2 ambient edges on its support lie outside R.

The argument strengthens the core-only bound of checkpoint 06. The main issue is that a bare edge can prevent enlarging a neighbourhood even if the added vertex has just one contact. We track which enlargement fails and charge the simultaneous failures separately.

## Inputs and degrees

The numbered checkpoint references are to the continuation snapshot through 44ThreeHeavy, as audited in the [order-24 transfer](../critical_transfer/Order24.md) at f91105be. In particular Q has minimum degree eight, maximum degree at most ten, and at least 105 edges. By checkpoint 02 J has at most 109 edges. By checkpoint 05 the complementary induced subgraph of every triangle-free eleven-set in Q has minimum degree at least two.

If v had at least eleven neighbours in J, choose eleven containing all its Q-neighbours. They are triangle-free in Q by K₄-freeness of G, leaving v isolated in the complement in Q. This proves the degree bound. Moreover, for a vertex v of degree ten in J and any nonneighbour x in C other than v, the common neighbourhood in J contains an edge. Otherwise the ten neighbours together with x give the same contradiction.

Suppose J has 109 edges. For the rest of this proof inner degrees and contacts use J. With f vertices of degree ten the counts at degrees 8, 9, 10 are

    (n₈,n₉,n₁₀) = (f−2,26−2f,f),     2 ≤ f ≤ 13.

There are at most four edges outside Q in J. Every eight has zero bare edges in J and every nine at most one. Every vertex has ambient degree at most 13 because its neighbourhood is safe.

## Coverage and payments

The exterior Y = V(G) ∖ C has 43 vertices, of which at most ten are low. Its marked restriction has a good colouring since a critical subgraph would require at least 22 lows. Use the bare edges and one colour on Y as a triangle-free comparison graph whose independent sets are safe. We use counts on all of Y.

For a safe anchor set S inside C let n(y) be the number of contacts of y in Y with S. Let c count those reached and m count marked singles, those with n(y)=1 via a marked edge. Put

    w₂ = Σᵧ min(2,n(y)),        X = w₂ + c − m/5.

Use the private-group inputs of checkpoint 01, 02 and 06. For each anchor select a maximum ambient independent subset of its marked singles, with j selections in total. Write q=c−j, r₅ for the number of anchors with five marked singles and P for the number of bare singles. Then 5j≥2m, m≤2j+r₅ and w₂=2c−P−m. Thus

    X ≥ max(2q,3q−P),       w₂ ≥ 2q−P−r₅,       c−m/5 ≥ q.

The exterior arguments use only the comparison, the degrees and the actual incidences. The table lists upper bounds on P in order starting at the minimum q. For higher q use X≥2q.

| Number of anchors | Minimum q | Bounds on P | Floor L for X |
|---:|---:|---|---:|
| 8 | 26 | 25 | 53 |
| 9 | 30 | 18−2r₅, 26−2r₅, 30 | 66 |
| 10 | 35 | 24−2r₅, 31−3r₅, 33−3r₅, 35−3r₅ | 77 |

Call two distinct contacts x,y of an exterior vertex deficient if they are nonadjacent in J and have at most one common neighbour there. Neither is a ten. At the root x its neighbourhood in J can be enlarged by y to a safe set unless their unique common neighbour has a bare edge to y. A failure in this direction requires that y be a nine. Adding an anchor of inner degree p increases X by at most 2(13−p).

Use units of **one twentieth**. At an exterior vertex charge the incidence to x the largest applicable payment over its deficient partners y for which x allows enlargement by y. Use zero when none apply. For f ≥ 3 the payments are

| Degree of x | Partner 8 | Partner 9 |
|---:|---:|---:|
| 8 | 12 | 20 |
| 9 | 10 | 15 |

The payments at x over all its exterior neighbours are bounded by 20(X−L) for its neighbourhood. Indeed the possible gains in X for the four entries are at least 3, 5, 2, 3 respectively, and x has at most 13−deg_J(x) exterior incidences. Only the gain 2 requires explanation. For a nine enlarged by an eight, the enlarged ten-set has X≥78 except possibly at q=36, P=31. Then r₅=0, w₂≥41. Removing the added anchor leaves w₂≥36 and at least 27 bare singles, since a ten-set has at most four private members per anchor. Thus q≥32 on the nine-set, giving X≥68 there. For f=2 there are no eights. An enlarged ten-set has w₂≤40, forcing q≥39 by the table, hence X≥78. Pay **20** at a nine for every allowable nine partner, again taking the maximum.

Write B for the sum of payments at one exterior vertex and z for its number of deficient pairs failing in **both** directions. Such a pair consists of two nines with bare edges to the same unique common neighbour. At most two such pairs exist globally, since each inner vertex has at most two bare edges, each partner has only one, and J has at most four bare edges. Each pair can occur at most four times by exterior degree capacity at a nine. Thus Σ z ≤ 8.

## Local inequality

For an exterior vertex with k contacts let D sum their inner degrees dᵢ, U be the size of the union of their inner neighbourhoods, M count positions in that union reached just once via a marked incidence to the exterior vertex, and T sum multiplicities above two, truncated below at zero. Then

    20(D−U+T) + 4M + B + λz ≥ Σ p(dᵢ) − c₀.                 (1)

| f | p(8) | p(9) | p(10) | c₀ | λ |
|---|---:|---:|---:|---:|---:|
| 2 | — | 80 | 80 | 120 | 20 |
| 3 | 80 | 90 | 95 | 150 | 10 |
| 4 through 13 | 80 | 87 | 92 | 144 | 10 |

Here is a hand check. Every contact adjacent to another contact has a marked incidence to the exterior vertex. Each isolated contact is absent from the union.

* At k≤1 the right side is nonpositive. At k≥5 use 20d−p(d)≥80 and U≤24. At k=4 if there is an isolated contact use U≤23. Otherwise M≥2U−D. For clarity, at f=2 the four contributions 20d−p(d) already total at least 400. At f≥3 they total at least 320 and c₀≥144, so it suffices to save 16 units. Either U≤23 or M≥48−D≥8.
* At k=2 the right side is at most 40. Two or more common neighbours suffice. Adjacent contacts give M≥2U−D, also sufficient. For a deficient pair with no common neighbour both pay. For degrees (8,8), (8,9), (9,9) the payments are 24, 30, 30 against respective targets at most 16, 23, 30 for f≥3. With one common neighbour the first term pays 20 and the remaining payments including λz are at least 10. At f=2 the target 40 is met by two payments of 20 or by the common neighbour and at least 20 more.
* At k=3 put L₃ equal to the sum of the three pair intersection sizes, and t their triple intersection size. Then D−U+T=L₃ and U=D−L₃+t. With j isolated contacts, L₃≥D−24+j+t. For j=0 all singleton hits are marked, giving M≥D−2L₃. For j=1 use M≥d₁+d₂−2L₃ where d₁,d₂ are the smallest degrees. For j=3 use M≥0.

The table shows upper bounds on the triple target and the remaining positive shortfall after these last estimates with L₃ at its minimum ignoring t. Each unit increase in L₃ saves at least 12 more units for j=0,1 and 20 for j=3.

| Degrees | Target at most | j=0 | j=1 | j=3 |
|---|---:|---:|---:|---:|
| 8,8,8 | 96 | 0 | 20 | 36 |
| 8,8,9 | 103 | 0 | 15 | 23 |
| 8,8,10 | 108 | 0 | 8 | 8 |
| 8,9,9 | 110 | 0 | 6 | 10 |
| 8,9,10 | 115 | 0 | 0 | 0 |
| 8,10,10 | 120 | 0 | 0 | 0 |
| 9,9,9 | 120 | 0 | 0 | 0 |
| 9,9,10 | 125 | 0 | 0 | 0 |
| 9,10,10 | 130 | 0 | 0 | 0 |
| 10,10,10 | 135 | 0 | 0 | 0 |

For j=1 a positive shortfall requires L₃≤3, so some pair with the isolate is deficient. For j=3 it requires L₃≤5, again giving a deficient pair. Each such pair alone pays at least 10 including λz. A pair of eights or any deficient pair with disjoint neighbourhoods pays at least 24.

Only the following larger shortfalls need checking.

* For three eights, 24 covers all except j=3 and L₃=3. Then at least two pairs are deficient, so all three eights pay 12.
* For two eights and a nine, a shortfall above 10 needs j=1 and L₃=2, or j=3 and L₃=4. In either case t=0. Unless a pair already pays at least 24, the deficient pairs have one common neighbour apiece and involve the nine. At least two such pairs are needed, since one alone would force L₃≥3 or L₃≥5 respectively. Their common neighbours are distinct as t=0. The nine has at most one bare edge, so at least one eight pays 20, and the nine pays 10.

This completes (1). The independent replay in [boundary24.py](boundary24.py) enumerates the exact Venn regions of pairs and triples, their adjacency patterns and possible failures of enlargement. It uses no optimisation library. It also checks k through 13 and the final gaps.

## Summation

Summing D+U−T−M/5 over the exterior gives the sum of X over the inner neighbourhoods. Cancel Σ B against the available excess at the roots. Since 40d−p(d)>0, applying the full exterior capacities and Σ z≤8 gives

    20 Σ n_d L(d) ≤ 43c₀ + 8λ + Σ n_d (13−d)(40d−p(d)).

For f from 2 through 13 the left minus right sides in order are

    240, 5, 16, 36, 56, 76, 96, 116, 136, 156, 176, 196.

All are positive, proving the theorem.

## Consequences for the union

Let M_Q, M_R count edges and T_Q, T_R count triangles of Q and R. The union has a full-column-rank triangle versus edge incidence matrix over the reals. A nonzero kernel vector would restrict nontrivially to some minimal core, and each triangle there meeting its support would see both signs. Colour the remaining proper subgraph by minimality for a contradiction. Restricting to columns outside Q therefore gives T_R−T_Q≥M_R−M_Q. The [strict bound](../critical_transfer/Strict.md) gives T_Q≥M_Q+1 for Q of order 24, so T_R≥M_R+1 even with other active vertices.

When a=24, put m=M_R−M_Q. We now know 0≤m≤3. Each of these m additional edges is in at least two triangles of R by the minimum codegree in its own critical core. If tᵢ counts triangles containing i additional edges then t₂+2t₃≤⌊m²/4⌋. Indeed for m≤2 this is immediate. For m=3 the only possible violation requires every pair to share a triangle with no triangle containing all three. Then the edges form three spokes whose other endpoints form a triangle, forbidden by K₄-freeness. Consequently

    T_R−T_Q ≥ 2m−⌊m²/4⌋ ≥ m+1   for 1≤m≤3.
    T_R ≥ M_R+1+[m>0].

In particular equality at M_R+1 forces R=Q. The number of tens in R is between the number in Q and that number plus 2m. The number of nines is E minus twice the number of tens, since all degrees are between eight and ten. The individual ten-link conditions in the imported catalogue apply to Q and need not hold for the enlarged union.

For any core of order q, put S=A ∖ V(Q), s=a−q, and m₀ the number of edges of R[V(Q)] outside Q. Counting incidences at S and using the K₄-free Turán bound gives the additional separation

    E ≥ E_Q + 2m₀ + max(0, 8s − 2⌊s²/3⌋).

Indeed the number of edges touching S is at least 4s and at least 8s−e_R(S). For example an order-24 core with one further active vertex forces E≥26. This last example uses M_Q≥105. The ambient edge exclusion only needs the transferred order-24 results through the 105-edge lower bound, independently of the newer maximum-nine and strict-triangle arguments.
