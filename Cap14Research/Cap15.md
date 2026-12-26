# Safe sets and colourability at literal cap 15

A marked edge lies in a triangle. A bare edge lies in none. A safe set avoids bare edges and triangles. Write W(G) for the sum of degrees plus bare degrees, so each unordered bare edge contributes four and each marked edge contributes two.

The short proof uses the cap-14 theorem to find a safe 16-set from order 101. A direct proof gives colourability at literal cap 15 from order 95. A further comparison argument gives an independent 16-set in every triangle-free graph from order 99. Together these give the following results for K₄-free graphs.

| Order | Conclusion |
|---|---|
| n ≥ 95 | Under literal safe-set cap 15 the marked graph is colourable with two colours and no monochromatic triangle. |
| n ≥ 95 | Every host has a safe set of size at least min(16,H(n)). In particular, τ(G) ≤ n − H(n) if H(n) ≤ 16. |
| n ≥ 99 | Every host has a safe set of size at least 16, so τ(G) ≤ n − 16. |

The main names in `Erdos151.GeneralLower.PaidDeletion` are `colourable_of_cap15`, `transversal_min_sixteen` and `safe_sixteen_of_99_le`. If the literal cap fails, a safe 16-set exists. If it holds, `safe_of_colourable` gives a safe set of size H(n). The cap-14 theorem continues to give min(15,H(n)) from order 85. No value of H(n) or assumption about a high count, signing, retained assignment, scalar contact budget or conditional comparison floor enters the new proofs.

## The independent shortcut at order 101

[GeneralCap15Shortcut.lean](../GeneralCap15Shortcut.lean) imports only the cap-14 direct proof and safe-density lemmas. Consider a host of cap C with maximum degree at most C and n ≥ 5C. For each v take the graph on the vertices outside its closed neighbourhood. Compute the bare edges **inside** this induced graph. An edge can become bare when the restriction removes the last triangle containing it.

`NonNeighbours.width_sum_le` proves

    Σᵥ W(G − N[v]) ≤ 2 Σₓ dₓ(n − 2dₓ).

For each oriented edge xy use the price (n−2dₓ)+(n−2dᵧ). A bare edge has disjoint endpoint neighbourhoods. It survives in at most n−dₓ−dᵧ non-neighbourhoods and costs two each time. For a marked edge fix a common neighbour z. The edge costs at most one per centre, plus one if it survives and becomes bare. In that event the centre must be adjacent to z. The centre z itself would remove both endpoints. Thus the total cost is at most n+d_z ≤ n+C ≤ 2(n−dₓ−dᵧ). Summing oriented prices gives the formula. This combines the triangle and edge bookkeeping into one estimate.

Take C = 15 and n = 101. A neighbourhood is safe by K₄-freeness, hence every degree is at most 15. Each non-neighbourhood has at least 85 vertices. Any safe set there extends by its centre, so the induced cap is at most 14. The relabelling in `cap_comap` and `width_comap` transports this cap and counts only triangles inside the selected set. By `colourable_of_cap14` and the unconditional 85-vertex comparison floor 551, each such graph has width at least 4·551 = 2204. The summed upper bound is at most 101·2130 since 2d(101−2d) ≤ 2130 for d ≤ 15. This is impossible. Restriction to 101 vertices gives `no_cap15_of_101_le`, `safe_sixteen_of_101_le` and `transversal_sixteen_of_101_le` for all larger orders. This proof needs no cap-15 walk. To check just this file with the pinned d63fba2 dependencies on `LEAN_PATH`, run `lean -j1 -M16384 -s65536 GeneralCap15Shortcut.lean` from the repository root.

## Witness estimates for the direct argument

[GeneralCap15Direct.lean](../GeneralCap15Direct.lean) uses the shortcut for n ≥ 101. Suppose next that 95 ≤ n ≤ 100 and a host of cap 15 has a noncolourable marked graph. A witness Q is a minimal noncolourable subgraph of the marked graph. Its order counts vertices incident to an edge and F(Q) is twice its edge count minus eight times its order.

[GeneralCap15Witness.lean](../GeneralCap15Witness.lean) proves the following.

* `GeneralLower.order_floor_cap15` gives order at least 24. A smaller witness leaves at least 72 exterior vertices. For a witness vertex of degree d, let A be its witness neighbourhood and h = 15−d. Write load for the sum over A of witness degrees minus 8d, and c for the number of exterior contacts into A counting each exterior vertex at most twice. Then load + c ≤ 7d.
* `GeneralLower.minimal_excess_fourteen` gives F(Q) ≥ 14 for **every** K₄-free minimal witness of order at least 24. Otherwise parity gives F(Q) ≤ 12. Relabel the support into 67 positions using `Relabel.room` and `Relabel.exists_copy`. The pressure identity gives a total slack plus 312 times the triangle surplus over edges of at most 1524·12 − 760·24 = 48. Both terms are nonnegative. Hence triangles equal edges and no vertex has degree at least ten, which would cost 73 slack units. The existing `LowerDensity.square_bound` would then give 48 ≤ 2·order(Q) ≤ 3F(Q) ≤ 36.

For the order calculation, pool the exterior vertices missing A and selected private marked contacts. For each anchor take one such contact if it has one or two candidates, and two nonadjacent ones if it has at least three. Write z for the pool size and p for the number of private bare contacts at an anchor. The allowance bₚ is h+1 for h ≤ 1 and max(3,p) otherwise. In the first case, at most one representative at the anchor can be selected. In the second case the constant 3 covers five marked and two bare contacts. For total allowance b, `exterior_family_seven` gives

    72 ≤ c + z,      144 ≤ c + 2z + b.

A safe subset of the pool extends A, so its cap is at most h. The existing comparison floors for caps 0 through 7 bound z by 0, 2, 5, 8, 13, 17, 23, 29 respectively and leave r = hz−2·core_h(z) units for all group charges. Returning one anchor and using all p of its private bare positions leaves room t = h+1−p for a safe set in their common non-neighbourhood. This bounds that non-neighbourhood by ⌊t(t+3)/2⌋. Each private position has at most t+1 singleton contacts. The group charge is therefore at least

    max(0, z − ⌊t(t+3)/2⌋ − p(t+1)).

For each h,z a checked integer pair a,u gives a·bₚ ≤ u + group charge for every p. Thus ab ≤ du + r. The resulting upper bounds on the load at degrees 8 through 15 are 12, 12, 6, 2, −1, −4, −14, −24. These imply `Order27.Limits` and hence order at least 27 by `Order27.order_of_limits`, a contradiction to the putative order at most 23. Only the floor 24 is used in the walk.

## A reserve for a maximum-payment walk

[GeneralDirectWalk.lean](../GeneralDirectWalk.lean) works at arbitrary literal cap C. At a remainder P let U be its live vertices, the union of all supported witnesses contained in P. For x in U put

    bₓ = number of ambient bare neighbours in P
    eₓ = number of ambient marked neighbours in U minus 8
    rₓ = C − 8 − bₓ
    tₓ = 2rₓ − eₓ
    E = Σ_U eₓ
    M = 2 Σ_U rₓ + twice the number of bare edges inside U.

The witness minimum degree and the cap on the safe host neighbourhood give 0 ≤ eₓ ≤ rₓ. Thus M ≥ 2E. The actual payment at x is 4C − 16 − 2tₓ. Choose a vertex of minimum tₓ. For every ℓ ≤ |U| the sum over U gives ℓ·tₓ + E ≤ M.

The key update is `reserve_erase`. If U′ is the next live set, then U′ ⊆ U ∖ {x}. A surviving deficit increases by one precisely for a bare neighbour of x. The disappearing internal bare edge contributes both orientations to the decrease of M, covering that increase in twice the deficit. All other discarded deficits are nonnegative. Consequently M′ + 2rₓ ≤ M and in particular M′ + tₓ ≤ M, with arbitrary live-set shrinkage.

Suppose witness order is at least q > 0 and excess at least β ≥ 8. With k+1 deletions remaining we have |U| ≥ q+k and E ≥ β+8k, by the actual last witness and `energy_erase` on every earlier step. The theorem `weighted_suffix` proves for suffix payment p

    (q+k) · (p − (4C−16)(k+1)) + 2(k+1)M ≥ Bₖ,
    B₀ = 2β,
    Bᵢ = floor(((q+i) Bᵢ₋₁ + 2(q−1)(β+8i))/(q+i−1))   for i ≥ 1.

The induction combines the tail bound, (q+k)tₓ + β + 8k ≤ M and M′ + tₓ ≤ M. Termination is by strict decrease of the live count. `weighted_walk` starts at the full host. For (q,β) = (24,14) the first ten bonuses are 28, 71, 129, 201, 286, 384, 495, 618, 753, 900.

## Two estimates on the same walk

1. **Triangle surplus.** [GeneralWalkRank.lean](../GeneralWalkRank.lean) proves `walk_triangle_rank`. Let A be the active set of size s, the union of all witness supports at the root. Let T(S) count triangles entirely inside S. For a walk of length j = k+1,

       2T(A) ≥ 8s + β + 8k.

   Start with a witness of the last live vertex. Its triangles already pay for its edges by criticality. Process preceding deletions backwards. Each earlier witness has a nonempty set U of new vertices, including the deleted vertex. If it meets the accumulated set, the critical cut has at least eight edges. The degree sum over U plus that cut equals twice the number of edges incident with U. This pays at least 8|U|+8. If disjoint, the intrinsic excess bound gives the same estimate. The incident triangle rank charges only triangles hitting U, hence disjoint from the triangles already used. Finally extend to the active set by `active_rank_extend`.

2. **Load on original active vertices.** In [GeneralActiveLoad.lean](../GeneralActiveLoad.lean), S is the intersection of the remainder P with the **original** active set, so |S| = s−j. Write L for the sum over S of twice the bare degree plus the marked degree into P, always using ambient labels. At the root L ≤ 22s−E, where E is root live energy. Deleting x removes its row into P and its column from the other members of S. The row pays at least half the step payment and the column contains at least eight marked incidences because x is live. Thus

       2L + p + 16j ≤ 2(22s−E).

   The surviving live set can be smaller than S. The identity `sides_active_load` holds on S because every bare edge occurs on both untrimmed sides and every marked edge on exactly one.

## Pricing width and reserve on the host

The root live set is the active set of size s. Write W for the raw graph width, counting each bare edge four times and each marked edge twice. The local inequality is [`WalkPrice.test`](../GeneralDirectPrices.lean). A row consists of marked degree m, bare degree b, bare and marked degrees into the active set a and q′, and the active flag. Write d = b+m. We check every row with d ≤ 15, m ≠ 1, a ≤ b and q′ ≤ m, requiring q′ ≥ 8 on active vertices. The local terms of W, M and E are

    d+b,      [active]·(2(7−b)+a),      [active]·(q′−8).

Two directed cuts supply the extra constraints. The generalised [repair argument](../GeneralCap14Repair.lean) bounds the charge for a target set by the clipped count plus the repair allowance. The allowance at cap C, degree d and bare degree b is the maximum over 0 ≤ u ≤ C−d and 0 ≤ z ≤ j = C+1−d−u of

    2(C+2+[j>1])u + 2jb + (d−b)·min(C−2+z, 2z+privateCap(j−z)).

The value u counts independent addable outsiders and z counts bare positions in a marked repair group. For C = 15, `bill_eq` checks the fast form at all 136 pairs. For C = 14, the previous `repairBill_eq` and its consumers remain available.

* `active_reserve_sum_rank` sums active roots against all destinations, using the triangle surplus above. Each active triangle contributes six to the codegree sum. The remaining charge after subtracting 24 per active vertex is at least 3(14+8k). Using 95 as reference order adds 4(n−95)s.
* `inactive_reserve_sum_of` sums inactive roots against active destinations. It accounts for unused columns on the reverse cut.
* `hit_at_sum` gives another bound for the reverse cut. At a vertex of degree d, the set of individually addable outsiders has no independent set larger than 15−d. The binomial bound on its size is strictly less than (18−d choose 3). Every other non-neighbour costs at least two clipped units. Both reverse bounds can use a lower bound on s.
* The two signed flows on the bare and marked crossing edges cancel separately. The multipliers of the three inequalities are nonnegative.

[GeneralCap15Prices.lean](../GeneralCap15Prices.lean) provides two energy prices and thirteen width prices. Each is checked by kernel reduction on 3,966 local patterns. Writing R = 14+8k, the resulting `WalkPrice.bound` is

    wW + rM + a₀(3R + 4(n−95)s) + eE ≤ nI + (A−I)s.

Here A and I are the active and inactive coefficients of the price. If k ≥ 10 then s ≥ 34 and both R and E are at least 94. For s ≤ 43, the row `energy34` gives 200E + 13(3R + 4(n−95)s) ≤ 366s + 110(n−s). For s ≥ 44, `energy44` gives 500E + 42(3R + 4(n−95)s) ≤ 545s + 624(n−s). Both are impossible even at n = 95, and increasing n makes them stricter. Hence k ≤ 9.

## Mixed terminal comparison

[GeneralCap15Endpoint.lean](../GeneralCap15Endpoint.lean) proves cap-14 edge floors at orders 69 through 79 from the extended core-13 table. The existing table handles 80 through 89, and the lift lemma holds the last value constant thereafter. All floors count unordered edges. No comparison seed is added.

Put g = n−95, m₀ = 94−k, m = m₀+g. For each depth the two checked lines ad+u and td+v, with t ≤ a, satisfy

    d² + F₁₄(m−1−d) ≥ max(ad+u, td+v) + g(5+⌈d/2⌉)

for all 0 ≤ d ≤ 15 and 0 ≤ g ≤ 5. Use the second line on the s−j active survivors and the first elsewhere. Since the rounded half-degrees sum to at least the edge count, the summed deficiency inequality on one side with e′ edges and active degree sum L′ gives

    (m₀−2a)e′ ≥ mu + 5gm + (v−u)(s−j) − (a−t)L′.

Set λ = m₀−2a > 0, c = a−t ≥ 0. Add the two inequalities, use the upper estimate on L, and apply `raw_terminal_width` with its nonnegative crossing credit. Dropping 20g² gives

    λW ≥ 4(m₀u + (v−u)(s−j)) − 44cs + 2cE + 16cj + (λ+c)p + 4g(u+5m₀).

Multiply by ℓ = 24+k and insert the payment estimate. This gives the lower bound on ℓλW + 2j(λ+c)M in `Direct15.endpoint_lower`. For the strict reverse, choose the width price at min(s,39). The reserve coefficient left after cancellation is ℓλr−2j(λ+c)w ≥ 0, so M ≥ 2E and E ≥ R give a lower correction. The growth in g dominates the price of the extra inactive positions. At s = 39 the slope comparison covers all larger supports. `margins_checked` checks the remaining indices. This proves `Direct15.exclude`.

At order 100 the summed deficiency line 49d+22 yields a floor of 1,100 edges for a triangle-free comparison side. Even the entire host has at most 750 edges. Thus colourability at literal cap 15 gives a contradiction there. Restriction gives `no_cap15_of_100_le` at every larger order as well.

## From the order-49 equality case to order 99

This final sharpening uses triangle-free comparisons. It leaves the preceding proofs intact. Write F(c,m) for a lower bound on the number of unordered edges in a triangle-free graph on m vertices with independence number at most c. At a vertex x of degree d the closed-neighbourhood deletion has m−1−d vertices and independence number at most c−1. Because the neighbourhood is independent, the number of edges removed is exactly the sum of the degrees of its members. Thus for e edges,

    e ≥ Σ_{y∈N(x)} d_y + F(c−1,m−1−d),
    me ≥ Σ_x (d_x² + F(c−1,m−1−d_x)).

[GeneralComparison49.lean](../GeneralComparison49.lean) uses only the unconditional core-9 and core-10 child rows to prove `Deficiency.floor49`, namely F(11,49) ≥ 182. Here is the equality argument.

1. On 40 vertices at cap 10, the child costs dominate 4d+96 with at least one extra unit except at d = 6. Thus e ≤ 120 forces every vertex to have degree six, by `Deficiency.regular40`.
2. On 49 vertices at cap 11, the line is 5d+144. If e ≤ 181, the second inequality forces e = 181 and leaves only 3 units of slack. Degrees seven and eight cost nothing extra, degree six costs two, and all other degrees cost at least four. A lone six would have neighbour sum at least 42, while F(10,42) ≥ 140 permits at most 41. Therefore there are 30 sevens and 19 eights.
3. For each vertex y let t(y) count neighbours of degree seven. The first inequality with F(10,41) ≥ 130 and F(10,40) ≥ 120 gives t(y) ≥ 5 on sevens and t(y) ≥ 3 on eights. Suppose an eight x has t(x) = 3. The graph left outside its closed neighbourhood has 181−(3·7+5·8) = 120 edges, so is 6-regular. Each of its 27 sevens in the original graph now has just one neighbour in N(x). This gives 27 walks of length two from x to a seven. Counting by the middle vertex gives at least 3·5+5·3 = 30. This is impossible.
4. Thus every eight has at least four neighbours of degree seven. The sum of all t(y) is at least 30·5+19·4 = 226 but also exactly 30·7 = 210.

In [GeneralCap15NinetyNine.lean](../GeneralCap15NinetyNine.lean) a single improved entry at each level suffices. All other entries use the previous unconditional floors.

| Cap c | Order m | Line under d² + F(c−1,m−1−d) | New edge floor |
|---:|---:|---|---:|
| 12 | 59 | 7d + 200 | 263 |
| 13 | 70 | 7d + 293 | 367 |
| 14 | 84 | 11d + 393 | 533 |

The conclusion at 99 uses `Deficiency.odd_impossible`. Assume independence number at most 15. The total degree deficit Δ = 99·15−2e is odd and nonnegative. For every d < 15 the new floors give 15d+F(14,98−d) ≥ 743. Thus at a deficient vertex of degree d, the sum of deficits in its neighbourhood is at least 743−e > Δ/2. One neighbour must be deficient too. The two neighbourhoods are disjoint, which is impossible.

This proves `indep_sixteen_of_99_le` and `sixteen_le_H_of_99_le` independently of the colourability argument. Combining the latter with the cap-15 result gives `no_cap15_of_99_le`, `safe_sixteen_of_99_le` and `transversal_sixteen_of_99_le`. The lower bound on H gives no upper bound on it.

## Independent checks

Run `python -B ReplayCap15Direct.py` from the repository root. It checks the non-neighbourhood inequality on all 1,024 labelled five-vertex graphs padded to the degree requirement, including 780 occurrences of marked edges becoming bare. It also checks the 752 private-group inequalities and solves the corresponding integer knapsacks, evaluates all repair maxima, verifies 59,490 local price inequalities, checks the comparison lines and tests the walk bonuses by backwards minimisation. It verifies all 4,200 triples (n,s,k) with exact fractions. The smallest width margin is 55404/47125 at (95,29,5). The final comparison replay checks the degree constraints at 40 and 49, the new supporting lines and all 15 deficient degrees at 99.

The [build instructions](README.md#reproduction-and-separate-research) include the original cap-14 results, this extension and the import smoke test. The [checkpoint](../GeneralN_Checkpoint.md) records build measurements and the axiom audit. Python supplies a separate replay. Lean checks the inequalities from the graph inputs and the finite data in the source files.

### Why a direct substitution at order 94 fails

The last test in `ReplayCap15Direct.py` is a diagnostic outside the proved range. Even granting a witness of order 24 and excess 14, the summed constraints admit the following degree counts. Here a and q′ count bare and marked neighbours in the original active set.

| Count | Active | Degree | Bare | Marked | a | q′ |
|---:|:---:|---:|---:|---:|---:|---:|
| 7 | yes | 15 | 5 | 10 | 0 | 10 |
| 17 | yes | 15 | 7 | 8 | 0 | 8 |
| 14 | no | 14 | 14 | 0 | 2 | 0 |
| 42 | no | 15 | 15 | 0 | 2 | 0 |
| 14 | no | 15 | 15 | 0 | 3 | 0 |

The totals are W = 2586, M = 28 and E = 14. Both crossing flows cancel. The forward sum at order 94 is 762 against a requirement of 42. The two reverse balances are 0 and 140. One deletion can be charged 44 in this relaxation. Assign the terminal sides 635 and 636 edges, with active degree sums 241 and 243 and inactive degree sum 1029 on both. This respects the load bound with equality. For each side even the sum of the full values d² + F₁₄(92−d) is at most 93 times the edge count. Thus optimising just the supporting lines against these same values cannot rule out the rows.

**These counts cannot come from a capped host.** Take one of the 42 inactive degree-15 vertices with two active neighbours. All its edges are bare, so its neighbourhood is independent. Each of the 22 active vertices outside that neighbourhood must have a bare edge into it, or it could be added safely. Only the 13 inactive neighbours can supply one. Two outside vertices with a unique bare contact at the same neighbour could replace it together. They are nonadjacent because their edges to that neighbour are bare. Thus at least 2·22−13 = 31 bare incidences are needed. At least five of the 13 neighbours must have three active contacts. This would require 42·5 = 210 incidences from the last row, where only 14·12 = 168 are available. This illustrates the information lost by summing over all inactive roots. The test and this argument concern one histogram only.

The [subsequent order-94 proof](Cap94.md) formalises a stronger incidence bound for arbitrary target sets. It also counts the triples' own requirements and combines the general inequality with sharper witness and terminal comparison estimates to cover every order-94 host.
