# Bare incidence, contact and the literal cap 14

For the independent non-neighbourhood proof at n ≥ 101, colourability at cap 15 from n = 95, and safe sets of size 16 from n = 99, see [Direct colourability at cap 15](Cap15.md). [The order-94 extension](Cap94.md) lowers the colourability threshold to 94 and proves the missing incidence constraint for an arbitrary target set. The reproduction instructions below cover both caps.

## What is now proved in Lean

For a K₄-free graph on **any** number n of vertices at least 85, if every safe set has at most 14 vertices, the ambient marked graph admits a red/blue edge colouring with no monochromatic triangle. Here a bare edge lies in no ambient triangle. All other host edges are marked. A safe set contains neither a bare edge nor a triangle.

The entry point is [GeneralCap14Direct.lean](../GeneralCap14Direct.lean), in `Erdos151.GeneralLower.PaidDeletion`.

```lean
theorem colourable_of_cap14 {n : Nat} {G : SimpleGraph (Fin n)}
    (lo : 85 ≤ n) (h4 : G.CliqueFree 4) (cap : graphCap G 14) :
    Erdos151.General.Colourable G
```

Consequently every K₄-free graph of order at least 85 has a safe set of size at least `min 15 (H n)` by `safe_min_fifteen`. Its clique transversal number is at most `n - min 15 (H n)` by `transversal_min_fifteen`. If the actual `safeSetCap n = H n - 1` is at most 14, `noObstruction_of_cap_le_fourteen` proves the full exclusion for that order. The convenient wrappers `noObstruction_cap14_band`, `safe_cap14_band` and `transversal_cap14_band` retain the interval and cap equality from the earlier result.

There is no assumption of a witness order or excess floor, completion, absence of partial signings, retained assignment, supplied contact price, `Nine34` or `Ten`. The value of the Ramsey threshold throughout 85–97 is **not** asserted. For `H n > 15` the unconditional bound above is weaker than the full target. The earlier `reduced_cap14_band_excluded_core` and its certificate are unchanged. That theorem still asks for excess at least 18. The new direct proof never needs to replace its 18 by 16.

## The scalar inequality and its hypotheses

Write S for the union of all minimal noncolourable witness supports, s for its size, and I for the remaining vertices. At each vertex let d be its ordinary degree, m its marked degree and b its bare degree. Use the ambient partition even when counting into only part of the graph. Set

    X = sum over I of max(0,d−10)       B = sum over S of b
    D = 6s−B                            E = exc(J G)
    W = graphWidth G = sum of d+b       A = sum over S of bare degree into S.

Thus B counts an internal bare edge twice and a crossing bare edge once. The definitions in `DirectBand` are `X14`, `B`, `D14` and `insideBare`. The bridges to the actual cap are `debt_eq_B`, `D14_eq` and `X14_eq`.

* [GeneralCap14Bare.lean](../GeneralCap14Bare.lean), `active_bare_lower`. For any order, K₄-freeness, literal cap 14 and one witness Q suffice for

      59B ≥ (162+24(n−85))s + 37E + 18 exc(Q) + 96A.

  The optional `active_bare_lower_reduced` under `NoSigning G` gives

      12B ≥ (40+4(n−85))s + 4E + 3 exc(Q) + 16A.

  These estimates immediately forbid an all-active host at n≥85, since A=B then. The original scalar target at n=85 with s=85 would only require B≥233 and hence at least 117 bare edges.
* [GeneralCap14Scalar.lean](../GeneralCap14Scalar.lean), `scalar_large`. For n≥85 and s≥33 the graph estimates give

      28X + 18D + 100(n−85) ≤ 4980.

  At n=85 the requested right side is 4988. The equivalent incidence target `108s + 28X − (n+1)(n−27) ≤ 18B` is `bare_target_large`. The original X and D occur in `scalar_contact_large`. These conclusions use no terminal comparison.
* [GeneralCap14SmallScalar.lean](../GeneralCap14SmallScalar.lean), `scalar_of_witness` and `bare_target_of_witness`. For **any nonempty active set**, n≥85, K₄-freeness and literal cap 14 imply

      28X + 18D + 100(n−85) ≤ 4920
      18B ≥ 108s + 28X + 100(n−85) − 4920.

  The stronger estimate uses the proved order floor and total active excess at least sixteen. The latter follows either from the individual excess bound or from a one-deletion argument. It uses a comparison on a fixed number of active positions for s=27,…,32. Its proof is independent of the paid walk and the exclusion. The theorem `scalar_contact_of_actual_cap` discharges exactly `CoreBand.ScalarContact G` using only n≥85, K₄-freeness, `safeSetCap n = 14` and the host cap.
* [GeneralCap14Boundary.lean](../GeneralCap14Boundary.lean), `colourable_scalar_fails`, explains why quantifiers matter. On a hypothetical **colourable** host of literal cap 14 at orders 85–97 one gets the strict reverse scalar inequality. Here S is empty. The comparison on 89 vertices would need 890 unordered edges, impossible under the degree bound in the band. At 85–88 a comparison has at least 551 edges, so the ambient degree sum is at least 1102 and X≥1102−10n. This is a conditional implication. Existence of such a host is not proved. The theorem `scalar_iff_noncolourable` combines both directions. At the actual cap `not_colourable_of_cap` supplies noncolourability independently.

### Scope of the literal cap

[GeneralCap14Literal.lean](../GeneralCap14Literal.lean) separates the two cap statements. For 85≤n≤97, `literal_universal_iff` shows that the scalar bound holds for every K₄-free host with literal cap 14 if and only if **15≤H n**. The theorem `literal_failure_iff` characterises the failure even if one also imposes `Complete`, `NoSigning` and a retained link assignment. Here completion means that each nonadjacent pair has a common neighbour.

* In the presence of a scalar failure, `scalar_iff_noncolourable` forces a good colouring. This gives a safe set of size H n, so H n≤14.
* Conversely, by the definition of H there exists a triangle-free graph with no independent set of size H n+1. Take a maximal triangle-free supergraph. A missing edge with no common neighbour could be added, so the supergraph is complete in the above sense. All its safe sets are independent and the original independence bound still holds. This is `complete_at_H`, for every n. There are no marked edges. Signing is impossible and the empty assignment supplies retained links by `empty_retention`. **If H n≤14**, this is a graph of literal cap 14. The colouring is immediate, so `colourable_scalar_fails` applies.

This characterisation entails no assertion that H n≤14 at a particular order in the band. It also explains the role of the actual cap. The triangle-free example has a safe set of size H n by `exists_indep_H`, so it does not meet the stricter cap H n−1.

## Derivation

In this section, unqualified theorem names refer to `Erdos151.GeneralLower.PaidDeletion.DirectBand`. The comparison floors belong to its sibling `CoreBand`. File names have prefix `GeneralCap14`.

### Safe extensions and clipped contacts

* `critical_of_witness` in `Intrinsic.lean` transports the actual witness to the earlier order-independent `Order67.G11Core.Critical` API. The theorem `intrinsic_floors` gives order ≥21 and excess ≥8, using `Critical.twenty_one` and `Critical.excess_eight`. Each active vertex has at least eight marked neighbours in S.
* `Contact.lean` uses safety of ordinary neighbourhoods to get d≤14. The optional signing argument only improves the second bare incidence bound. In the main estimates a nonzero m can be as small as two. A single marked spoke is impossible since it is in a triangle.
* In `Pool.lean`, fix a root v. An outsider lies outside its closed neighbourhood. It is addable if inserting it in the open neighbourhood preserves safety. Let R be the addables and U a maximum independent subset of R, of size u. Every vertex of R outside U meets U. For each anchor in U, its private fibre consists of vertices of R with that unique contact. Two nonadjacent private vertices would replace the anchor in U. Thus the private vertices and their anchor form a clique. There are at most two private vertices. If there are two and d+u=14, each must have a common neighbour with the anchor in the root neighbourhood. Otherwise it could extend the saturated safe set. These common neighbours are distinct by K₄-freeness. If the anchor misses the entire root neighbourhood, it has degree at most 13. Otherwise v could be inserted in the anchor's full neighbourhood, by `full_meets`. This pays for a missing contact in the fibre count, dispensing with a diameter assumption. For M the nonaddable outsiders that meet U, `meeting_bound` gives

      2|R| + |M| ≤ (16 + [u+d<14])u.

* In `Repair.lean`, let j=15−d−u. The bare elements of a repair group are isolated in the group. Removing z of them reduces the remaining independence cap by z. A marked anchor already has two neighbours outside the group, so its column costs at most

      f(j) = max over 0≤z≤j of min(12+z, 2z+privateCap(j−z)).

  The allowance δ at a vertex is the maximum over 0≤u≤14−d of

      2(16+[u+d<14])u + 2jb + (d−b) f(j).

  Here `privateCap` and the underlying outsider and repair-group definitions come from the order-independent G11/G12 lemmas. `repairBill_eq` verifies the fast closed form on all 120 degree pairs. For a target set Y, an unused column is a bare neighbour of the root with no bare edge into Y. For each outsider x, the clipped count is the minimum of four and twice the number of bare contacts into the neighbourhood plus the number of nonisolated common neighbours of v and x. The theorem `directional_repair` proves

      4|outsiders ∩ Y| + 2·unusedColumns ≤ clippedTo(v,Y) + δ.

  This direction is important. A lower bound on the clipped contacts does not supply an upper bound on unrestricted repair supply.
  The expanded [graph replay](contact/ProbeActiveScalarExamples.py) optimizes this inequality over **all targets** for 373 roots of 21 incomplete graphs, with 244 nonadjacent pairs lacking a common neighbour. For each outsider take its gain, four minus the clipped cost. A positive gain can use at most one bare column. Include every outsider with positive gain and no such column. For each column include its entire positive-gain group when its sum exceeds two, the price of losing the unused column. This gives the exact maximum. Exhaustive subsets cross-check the calculation through nine vertices. The graphs have exact safe-set caps at most 14. Of the 373 roots, 81 have marked edges and 26 attain equality. These tests require no witness.

* `Hits.lean` gives another lower bound. `unhit_bound` uses the elementary Ramsey recursion for a K₄-free graph of independence number at most 14−d on the addable vertices. Their number is less than `choose (3+14−d) 3`. `first_contacts` charges at least two clipped units per nonaddable outsider.

### Summing the two directions

Let a and q count the bare and marked neighbours in S, h=b−a and r=m−q. Let t be the indicator of S and o=1−t. The two signed flows are h and r on S, and −a and −q off S. Each sums to zero. The per-vertex energy contribution is t(q−8).

`ActiveRank.lean` does not assume that the union of witnesses is minimal. Start from one witness Q. Each new witness adds at least four fresh triangles per newly covered vertex by `OMA.ramsey_core_incident_triangle_count`, minimum degree eight and the incident-edge identity. The new triangles cannot have been counted before. The induction in `witness_triangle_growth`, `active_rank_extend` and `active_triangle_sum` gives

    6·triangles(J G) ≥ 24s + 3 exc(Q).

In `Paths.lean`, `budget_total` counts ordered two-step walks by middle vertex. Charge two for a bare last edge and one for two marked edges. Returns and paths ending at a neighbour of the root have zero clipped contribution. The return subtraction is 2b+m at an active vertex. The triangle term above pays for active endpoints. At a pure vertex, reversing the contact and using the eight marked neighbours of an active vertex gives an extra loss P=max(0,16a−δ) by `pure_incoming`. Take P=0 at other vertices.

`Cuts.lean`, `Bare.lean` and `Hits.lean` now give the following three sums. In the second and third sums one can replace s by a lower bound l and put y=l−a−q. Set L=0,3,9,19 at degrees 14,13,12,11 respectively. Use zero for the whole term 2 max(0,y−L) below degree 11.

    K_A = 2(a+q)b + qm − P − o q − t(2b+m+24+4(84−d)−δ)
    K_I = 2(h+r)a + rq − 2h[a=0] − o(q + max(4y−δ, −2b))
    K_H = 2(h+r)a + rq − o(q + max(4y−δ, 2 max(0,y−L)))

    sum K_A ≥ 3 exc(Q) + 4(n−85)s       (active_reserve_85)
    sum K_I ≥ 0                         (inactive_nonneg)
    sum K_H ≥ 0                         (hit_nonneg)

The finite checks in [GeneralCap14Prices.lean](../GeneralCap14Prices.lean) enumerate the entire degree domain. The sets of possible values are 0≤m≤14 with m≠1, 0≤b≤14−m, 0≤a≤b and 0≤q≤m. The active choice requires q≥8. Each of 3,060 patterns is checked independently of whether all such vertices can coexist. The theorem `CutPrice.bound` combines the three inequalities with nonnegative coefficients. The two zero flows may have signed coefficients. In particular if K=K_A+28·bareFlow+16ta then

    6(K+25·markFlow) + 37t(q−8) + 162t ≤ 59tb.

Three other checked prices give the scalar estimate at s=33, 34–35 and ≥36.

### Direct width and a different paid walk

`Width.lean` uses two prices to deduce `energy_upper` and `order_upper`. In the presence of a witness, E<48 for n≥85 and n≤89. In particular the tests do not require assuming n≤97. The seven remaining width prices cover s=21,22,23,24,25,26–27 and ≥28.

In `Walk.lean`, choose a live vertex with **maximum remaining bare degree** at each step. Equivalently minimize its debt r, six minus that degree. The total debt on the current live set dominates its energy. There are at least eight remaining marked neighbours of the selected vertex. The payment is at least 40−4r. A surviving vertex incurs one extra debt unit only for a bare contact with the deleted vertex, and dropped vertices have nonnegative debt. Thus `debt_erase` gives D′≤D+6−2r with any amount of live-set shrinkage.

For a suffix with j further deletions after the current step, there are at least 21+j live vertices, so r≤⌊g/(21+j)⌋ when g bounds current debt. Propagate the **ceiling** g′=g+6−2r. The actual debt may drop below it. Starting with y≤g, a monotone lower tracker for the ceiling is

    advance(j,y) = y+6−⌊y/(21+j)⌋−⌊(y+1)/(21+j)⌋.

The two consecutive quotients cover the dip at a multiple of 21+j. In one step, payment+2g is at least 28+2g′. For a walk of length k+1, the earlier eight-unit energy decrease gives 8(k+1)≤E≤D and k≤4. Start g at D and y at 8(k+1). `paid_suffix` and `paid_walk` yield p+2D≥28(k+1)+2·finalDebt(k,y), respectively 56,108,156,204,248 at k=0,…,4.

In `Endpoint.lean` the two comparisons on the terminal set of size n−1−k use the previously verified `CoreBand.core13Floor_valid` and signed supporting lines. Each side has at least F unordered edges. `PaidDeletion.raw_terminal_width` on this same walk gives W=2(e₀+e₁)+p+2·credit. Crossing credit is nonnegative. On all 25 endpoint pairs `endpoint_lower` yields

    W + 2D + 20k ≥ 4F + fee(k) + 20k ≥ 2184 + 36(n−85).

The seven prices in `width_upper` give the strict reverse inequality. This closes `DirectBand.exclude`. There is no need to test inactive counts, optimize allowance tables, choose a parity class, or exclude a 27-vertex witness first.

## Why the old contact certificate cannot work

The direct result charges the two orientations of the contact estimate separately. The earlier `ContactSources` asks for a bound on the **total supply**. Even replacing the original supply by its clipped floor, before adding fuel, is too expensive. This can be proved without any witness or claim about the value of H.

* [GeneralContactComponents.lean](../GeneralContactComponents.lean) proves `ContactRouting.feasible_iff` for arbitrary integer demand minus supply on the vertices of any ambient graph. On each component of its bare subgraph the sum must be nonpositive. For necessity, pair the two charges on each bare edge inside the component. Their sum is at most zero. For sufficiency, choose a representative of each component. For each vertex send its signed residual along a bare path to that representative. Intermediate contributions cancel and the representative can absorb the component surplus. The resulting transfers are exactly skew. `sources_iff` applies this to the original contact interface, including its separate total budget. Neither completion nor the particular assignment r is used.
* [GeneralSafeDensity.lean](../GeneralSafeDensity.lean) uses the ambient cap c on a subset P, retaining ambient bare labels. Removing the closed neighbourhood in P of a minimum-degree vertex drops the cap by one. This gives 2|P|≤c(c+3). With d its degree and L its link, the drop in ordered edge count is at least 2d(d+1)−2d−2e(L)≥3d²/2 by Mantel. This is at least 14(d+1)−49. Induction for c≥7 and |P|≥7c−13 yields

      14|P| + 91 ≤ 2e(P) + 49c.

  The base c=7 would require at least 36 vertices when at most 35 are possible. If the remaining set is too small to apply induction, the minimum degree itself gives the bound. Thus n≤119 and the degree sum is at least 14n−595 at cap 14 for n≥85.
* [GeneralContactBudget.lean](../GeneralContactBudget.lean) checks all 120 repair bills in `degree_bill`. By `directional_repair` and `clipped_floor`, each contact floor is at least 24d−104. The sum is at least 232n−14280. Subtracting the next displayed right side leaves (n−85)(119−n)≥0. The theorem `floor_over_budget` gives

      sum of contact floors ≥ (n+1)(n−27) + 452 + 54(n−85).

  At n=85 this is 5,440 against 4,988. Fuel is nonnegative. At the actual cap, `no_contact_sources_cap14` proves `IsEmpty (ContactSources n G r)` given only n≥85, K₄-freeness and `safeSetCap n = 14`, since the structure itself includes the cap. This incompatibility concerns the old certificate. It does not exhibit an order-85 counterexample to the scalar inequality.

## Intrinsic witness excess

[GeneralWitness16.lean](../GeneralWitness16.lean) is a separate result in `Erdos151.GeneralLower`.

```lean
theorem minimal_excess_sixteen {n : ℕ} {Q : SimpleGraph (Fin n)}
    (h4 : Q.CliqueFree 4) (m : Minimal Q) (lo : 27 ≤ order Q) : 16 ≤ exc Q
```

Here order counts nonisolated vertices and excess is twice the unordered edge count minus eight times that order. The result holds with no ambient cap. `witness_excess_sixteen` specializes to each witness and `excess_sixteen_of_order_floor` converts the first member of the proposed (27,16) pair into the second.

1. By parity a violation has excess F≤14. [GeneralWitnessRelabel.lean](../GeneralWitnessRelabel.lean) uses the intrinsic G11 estimate 14q≤48F, so q≤48. Its `Relabel.Labels` transports the supported graph to 67 positions, padding with isolates. Minimality, K₄-freeness, order and excess are preserved in this step. No order-67 cap, comparison table or host hypothesis is imported into the theorem statement.
2. In [Witness16](../Witness16), `light_checked` verifies the seven light links and `pairs_checked` treats shared neighbours in every alignment for the three move types (1,2), (2,2) and (2,3). `programs_checked` checks 88 additional clauses in 159 steps on 34 of the 68 link matrices after the earlier pair and site tests. The finite reasoning uses natural-number bit vectors of colourings. `newClauses` proves the elimination sound by recolouring. `screen_data` checks the full 68 small matrices in 17 batches. `priceTests` combines these tests at degrees eight and nine with the existing degree-ten proof. No coverage certificate is required from a caller.
3. [Pressure.lean](../Witness16/Pressure.lean) uses the per-spoke bound max(484,52(d−4)) for 11≤d≤22. The sum of the nonnegative local slacks is at most 1524F−760q. If q≥27, this leaves only q=27 or 28 and F=14. For q=28, at most 56 slack forces every degree to be at most nine and equality between triangle and edge counts, contradicting `LowerDensity.square_bound`. At q=27 a degree of at least twelve would cost 1,400 slack when only 816 is available.
4. [Omission.lean](../Witness16/Omission.lean) applies `priceTests` again to the minimal extension of a prescribed path core. If another light vertex is missed, `two_omitted` gives at least two omitted vertices and `path_sixteen` gives order at least 17 for the core. Thus their number r satisfies 2≤r≤10. The loss Δ satisfies

       1524Δ ≤ 1524·14 − 760(24−r) + 2·4776 + 6354.

   The reverse charge uses the internal edges of the omitted set, the K₄-free Turán bound and an extra light-vertex bound when r=10. No r survives. Thus the necessary paths cover the light positions. [Density.lean](../Witness16/Density.lean) applies the second local table and cancels the opposite edge charges to give 12q≤23F. The last case would require 324≤322.

The independent [density calculation](density/Density.md) uses a different elimination at order 28 and a larger set of clauses. Its externally generated search results are unnecessary for checking the Lean proof. The direct colourability theorem only uses the earlier intrinsic floors 21 and 8.

## Independent witness order and the pair (27,16)

[GeneralWitnessOrder.lean](../GeneralWitnessOrder.lean) proves the following results in `Erdos151.GeneralLower`.

```lean
theorem minimal_order_or_exterior {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (k : G.CliqueFree 4) (cap : graphCap G 14) (sub : Q ≤ G) (m : Minimal Q) :
    27 ≤ order Q ∨ n ≤ order Q + 58

theorem cap14_witness_floors {n : ℕ} {G : SimpleGraph (Fin n)}
    (lo : 85 ≤ n) (k : G.CliqueFree 4) (cap : graphCap G 14) :
    OrderFloor G 27 ∧ ∀ Q, Witness G Q → 16 ≤ exc Q
```

[Sixty.md](order/Sixty.md) gives the proof in detail. It has three independent ingredients.

1. [WitnessOrder/Ceilings.lean](../WitnessOrder/Ceilings.lean), `Order27.limits_of_exterior`. Any subgraph of the host with minimum degree eight on its support and at least 59 exterior vertices has maximum degree at most eleven. Write w(v)=d(v)−8 in the subgraph. The sums of w on its links are at most 12, 12, 6 and 2 at degrees 8–11. For each link A, classify exterior vertices by their contacts with A. Keep all unhit positions and up to two nonadjacent positions with a unique marked contact at each anchor. For each subset K of anchors, retain A∖K and add the private bare groups of K to the exterior pool. This gives the enlarged pool a joint safe-set cap of 14−|A|+|K|. Summing the resulting bounds on ordinary neighbourhoods charges the private groups. On the kept set, the remaining cap is at most six. Minimum critical degree eight gives a colouring there and the existing unconditional small comparison tables apply. All labels used to test safety are ambient.
2. [Prescription/Sixty.lean](../Prescription/Sixty.lean), `Erdos151.Prescription.sixty`. On 67 labels, suppose a K₄-free graph admits a good colouring and X is a triangle-free set of at most nine vertices. If no good colouring makes every edge within X blue, the graph has at least **60 unordered edges**. The ten-position lemma is checked by `covered_all`, an induction over 7,365 matrices and 43,295 references. It verifies the labels, edge inclusions, alternatives and head maps. The old 65-edge hypothesis is not used or established. The original nine-position proof in [Order27.md](order/Order27.md) has its own external replay.
3. [WitnessOrder/Actual.lean](../WitnessOrder/Actual.lean), `Order27.order_of_limits`. Pad a putative support of size at most 26 with isolates. For each oriented edge (a,b), remove b and prescribe blue on the edges between neighbours of b distinct from and nonadjacent to a. Minimise the resulting graph subject to failure of this prescription and distinguish whether the centre a survives. The survivors at a dropped centre form a set whose members can afford their missing incident edges. Taking the union of all such sets rules out degree ten after excluding elevens. The final sum over eights and nines would give 13F≤q(F/2−4) for positive q≤26 and nonnegative excess F. This is impossible. The order conclusion combines with the intrinsic excess theorem above.

## How the small-support scalar proof works

Let Q be a witness. The degree partition gives D≥E, the order floor gives s≥27, and a separate cut estimate, `order_upper`, gives n≤89. The common step `scalar_of_energy` needs E≥16 and only exc(Q)≥8. There are two proofs of the aggregate bound, with different dependencies.

* `scalar_of_witness` uses the independent witness theorem, so E≥exc(Q)≥16. It does not invoke the width upper price or a live deletion.
* `scalar_of_order` uses just the order floor together with the next one-deletion argument. The wrapper `scalar_contact_of_actual_cap` takes this route. Neither proof uses the paid walk or the exclusion theorem.

For s≥33 use the same three scalar prices as before, with aggregate energy sixteen. For 27≤s≤32 an extra constraint on the weighted graph is needed.

### Aggregate energy without an individual excess-sixteen bound

In [GeneralCap14Restriction.lean](../GeneralCap14Restriction.lean), `active_energy_sixteen` uses only the original intrinsic floors 21 and 8. Write w(x) for the sum of the ordinary and bare degrees at x. Suppose deleting x leaves a colourable remainder. The two comparison graphs then give W≥4F(n−1)+2w(x). The k=0 case of the upper width price gives W+2D<2184+36(n−85), and the five proven one-deletion comparison floors have 4F(n−1)+56≥2184+36(n−85). Thus w(x)+D≤27 by integrality. This is `single_deletion_price`.

Now choose an active vertex x of maximum w on the active set. If it met that bound, the active load would satisfy

    20s+E−2D ≤ sum of w over the active set ≤ s(27−D),
    s(D−7)+E ≤ 2D.

But s≥21 and D≥E≥8. This proves `survives_max_weight`. The remainder still contains a witness of excess at least eight. Since x was live, the eight-unit drop of `PaidDeletion.energy_erase` gives E≥16. This argument does not require every witness to have excess sixteen or order 27.

### Why the two cuts need help

Here is an integral **histogram**, with each entry listing the number of vertices of one type. As above a and q count the bare and marked neighbours in the active set. All three aggregate inequalities and both flow balances hold at n=85, s=27, E=16.

| Active | d | b | a | q | Count |
|---|---:|---:|---:|---:|---:|
| Yes | 14 | 6 | 0 | 8 | 11 |
| Yes | 14 | 5 | 0 | 9 | 16 |
| No | 13 | 13 | 2 | 0 | 28 |
| No | 13 | 13 | 3 | 0 | 14 |
| No | 14 | 14 | 3 | 0 | 16 |

The three reserves are 92, 40 and 220, the flows vanish and the scalar demand would be 5,608. Already the individual neighbourhoods rule the histogram out. A pure vertex of degree 14 has three active and eleven inactive neighbours, forming an independent set. Every one of the 24 active vertices outside that set needs a bare contact into it. Otherwise it could be added safely. Only the eleven inactive neighbours can supply those contacts. Two outsiders with a unique bare contact to the same anchor can replace it together. They are nonadjacent since the contacts are bare, and the original neighbourhood is independent. Hence the 24 outsiders need at least 2·24−11=37 bare contacts, while those eleven neighbours supply at most 33. This example concerns the relaxation alone.

### A fixed number of retained positions

[GeneralCap14Average.lean](../GeneralCap14Average.lean), `restrict_average`, applies to any host. Give bare edges weight two and marked edges weight one. Write L for the sum of weighted degrees of a designated set S of s vertices. For 2≤t≤s, one can retain t vertices of S and every vertex outside S, so the decrease in ordered mass is at least

    θ L,     θ = 1 − t(t−1)/(s(s−1)).

One interpretation is to choose the t vertices uniformly. An internal edge loses both orientations with probability θ. For a crossing edge the two orientations contribute 2(s−t)/s per unit of weight to the expected decrease, at least θ times its one incidence in S. The Lean proof instead removes a vertex of maximum current weighted degree w in the designated set. Then sw≥L, the ordered mass drops by 2w, and the next L is at least L−2w. Induction proves the same bound and does not require a live choice.

Use the actual active set and retain t=26. Every such remainder is colourable on its ambient marked edges. A failure would contain a witness with support in the 26 retained active vertices. With F the comparison floor at order n+26−s, its two sides give remaining mass at least 4F. Also L≥2B+8s+E=20s+E−2D. Hence [GeneralCap14Restriction.lean](../GeneralCap14Restriction.lean), `support_comparison`, gives

    W ≥ 4F + θ(20s+E−2D).

The only additional line at m=79 is 9d+346, giving F=449 from the same core cap-13 table. For s=27,…,32 one has 16θ≤6. Thus 8W+6D≥32F+96+8θ(20s−16).

[GeneralCap14SmallPrices.lean](../GeneralCap14SmallPrices.lean) checks one choice of coefficients for all six sizes. With i=18676−308s the priced contact bound is

    182(2W+6D+7X) ≤ n i + (15816−i)s − 11(24+4(n−85)s) − 812·16.

The coefficients on the forward reserve, reverse reserve and energy are 11, 77 and 812. The bare and marked flows have coefficients 1826 and 155. Multiply the bound by 4/182, then subtract the lower bound on 8W+6D. This leaves the desired 18D+28X. The 30 cases of `support_checked` give a strict upper bound of 4921−100(n−85), with least rational reserve 75/403 at (85,32). Integrality then gives 4920−100(n−85). [CheckAverage.py](contact/CheckAverage.py) rechecks the 18,360 local prices, 106,225 one-deletion degree tests, the comparison lines, the histogram above, and the averaging inequality on small actual graphs.

## Reproduction and separate research

The checks used Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The cap-14 project baseline was `c20e0954a4fc44312c4551fc74acac0e2100fe7b`. The cap-15 extension starts at `d63fba2af6c2902a9805279b47ced38aed23ec67`. The order-94 extension starts at `d31d70ef0512e12e77a5816f26d4a4831001cb51`.

### Using a cached build

Lean normally loads the compiled proofs of imported modules from `.olean` files. This lets the order-101 shortcut run with just the matching cap-14 build on `LEAN_PATH`. For later edits, keep the pinned compiler and libraries, place the current object directory first on `LEAN_PATH`, and rebuild changed sources and downstream imports in order. Reuse an earlier build only when its inputs and objects still match. An unchanged source alone cannot establish that its imports are current.

For the shortcut alone, run `lean -j1 -M16384 -s65536 GeneralCap15Shortcut.lean`. With an up-to-date complete build the following checks use the existing objects.

```powershell
& lean -j1 -M16384 -s65536 --run Cap14Research/Dependencies.lean
if ($LASTEXITCODE -ne 0) { throw "Dependency audit failed" }
& lean -j1 -M16384 -s65536 --run Cap14Research/ReplayClosure.lean counts
if ($LASTEXITCODE -ne 0) { throw "Inventory failed" }
```

The first command checks the dependency and axiom lists. The second counts the declarations needed for a full replay. For a kernel check confined to the nine modules from `GeneralDirectWalk` through `GeneralCap15NinetyNine`, run `lean -j1 -M16384 -s65536 --run Cap14Research/ReplayDirect.lean cap15`. This uses the earlier results as compiled imports. The shortcut and shared price definitions are in the separate default group. Use `order94` in place of `cap15` to recheck just the 45 new modules over the previous compiled imports. When reusing those imports, put all the objects for each of `Prescription` and `WitnessOrder` together, since the first directory on the path containing the namespace can shadow its other directories.

### Clean build

This PowerShell example builds every new module and the import smoke test into an empty directory. It assumes the unchanged baseline dependencies are already on `LEAN_PATH`. Put source-matching G11 objects before any older caches. In particular the historical layer uses generated price modules. See the [order-67 build notes](../order67_lean/master/README.md), the [G11 rebuild driver](../Order67G11Rebuild.py) and the [general-order checkpoint](../GeneralN_Checkpoint.md) for those prerequisites. The new proofs require no generated inputs beyond the files in this tree and the baseline dependencies.

```powershell
$out = Join-Path ([System.IO.Path]::GetTempPath()) ("cap14-" + [guid]::NewGuid())
New-Item -ItemType Directory -Path $out | Out-Null
$env:LEAN_PATH = $out + [System.IO.Path]::PathSeparator + $env:LEAN_PATH
$modules = @("GeneralCap14Prices","GeneralDirectPrices")
$names = @("Intrinsic","Contact","Pool","ActiveRank","Repair","Paths","Cuts",
           "Bare","Hits","Scalar","Width","Walk","Endpoint","Boundary","Direct")
$modules += @($names | ForEach-Object { "GeneralCap14" + $_ })
$modules += "GeneralSafeDensity","GeneralCap15Shortcut","GeneralContactBudget","GeneralContactComponents"
$links = @("Words","Board","Pairs","Bank","LightData","Shift","Programs","ProgramsData",
           "ProgramChecks","Encoding","Project","Eliminate","Masks","MaskChecks",
           "Screens","Pressure","Balance","Omission","Density")
$modules += @($links | ForEach-Object { "Witness16/" + $_ })
$modules += "GeneralWitnessRelabel","GeneralWitness16"
$proof = @("Matrix","Frame","Heads","Shapes","Check","Tables")
$proof += @(0..15 | ForEach-Object { "Block{0:00}" -f $_ })
$proof += "Census","Sixty"
$modules += @($proof | ForEach-Object { "Prescription/" + $_ })
$order = @("Local","Cuts","Drop","Ten","Nine","Bridge","Actual",
           "Small","Singles","Extension","Charge","Ceilings")
$modules += @($order | ForEach-Object { "WitnessOrder/" + $_ })
$modules += "GeneralWitnessOrder","GeneralCap14Average","GeneralCap14Restriction"
$modules += "GeneralCap14SmallPrices","GeneralCap14SmallScalar","GeneralCap14Literal"
$modules += "GeneralDirectWalk","GeneralWalkRank","GeneralActiveLoad"
$modules += "GeneralCap15Witness","GeneralCap15Prices"
$modules += "GeneralCap15Endpoint","GeneralCap15Direct","GeneralComparison49"
$modules += "GeneralCap15NinetyNine"
$modules += "Prescription/Twelve","WitnessOrder/Response","WitnessOrder/EightLoad"
$modules += "WitnessOrder/CommonExterior","WitnessOrder/Survival","WitnessOrder/Reach"
$modules += "WitnessOrder/Payers","WitnessOrder/Recipients","WitnessOrder/Density"
$modules += "WitnessOrder/SmallDensity","General94Witness","WitnessOrder/SlackOne"
$modules += "WitnessOrder/Exterior94","WitnessOrder/SmallStars","WitnessOrder/FourTens"
$modules += "WitnessOrder/TightCuts","WitnessOrder/TenRetention","WitnessOrder/LightLimit"
$modules += "WitnessOrder/Order23","General94Floors","WitnessOrder/ClientFive"
$modules += "WitnessOrder/TwelveRetained","WitnessOrder/SharpDebits","WitnessOrder/SecondSurvivor"
$modules += "Cap94/TaggedPrices","Cap94/TaggedData","Cap94/Offsets","Cap94/CutPrices"
$modules += "Cap94/CutData","GeneralInactiveIncidence","General94Contact"
$modules += "WitnessOrder/WeightedMasks","WitnessOrder/SharpReceipts","WitnessOrder/SharpDensity"
$modules += "General94Profile","General94Walk","Cap94/Deficiency","Cap94/TaggedSum"
$modules += "Cap94/TaggedStep","Cap94/TaggedGraph","Cap94/Inside","Cap94/CutBound"
$modules += "Cap94/Endpoint","Cap94/Gate","General94Direct"
$modules += "General93Witness","General93Masks","General93Check","General93Data"
$modules += "General93Top","General93Sum","General93Row","General93Floor","GeneralImportSmoke"
foreach ($subdir in "Witness16","Prescription","WitnessOrder","Cap94") {
    New-Item -ItemType Directory -Path (Join-Path $out $subdir) | Out-Null
}
foreach ($module in $modules) {
    & lean -j1 -M16384 -s65536 -o (Join-Path $out "$module.olean") "$module.lean"
    if ($LASTEXITCODE -ne 0) { throw "Lean failed in $module" }
}
& lean -j1 -M16384 -s65536 --run Cap14Research/Dependencies.lean
if ($LASTEXITCODE -ne 0) { throw "Dependency audit failed" }
```

### Optional kernel checks

To repeat a full audit after the build, use the transitive replay with no argument. It also rechecks the earlier order-67 decision tables. There is no need to run each group separately first.

```powershell
& lean -j1 -M16384 -s65536 --run Cap14Research/ReplayClosure.lean
if ($LASTEXITCODE -ne 0) { throw "Transitive kernel replay failed" }
```

For individual groups, keep only the desired commands from this list.

```powershell
& lean -j1 -M16384 -s65536 --run Cap14Research/ReplayDirect.lean
if ($LASTEXITCODE -ne 0) { throw "Kernel replay failed" }
foreach ($part in "witness","prescription","order","scalar","cap15","order94","order93","links93") {
    & lean -j1 -M16384 -s65536 --run Cap14Research/ReplayDirect.lean $part
    if ($LASTEXITCODE -ne 0) { throw "Kernel replay failed for $part" }
}
```

`ReplayDirect.lean` invokes the pinned kernel replay API on each of the eight groups of modules. It rejects new axioms and unexpected unsafe or partial declarations. The compiler's seven generated recursion helpers are skipped and their logical definitions rechecked. See the script for the exact imports and duplicate declaration checks. `Dependencies.lean` checks the compiled dependency closures, including the independence of both direct proofs from the scalar result. The cap-14 argument uses the earlier intrinsic floors. The cap-15 argument uses its own order and excess lemmas for 95–100 and the cap-14 result for the non-neighbourhood proof above that range.

The [transitive replay](ReplayClosure.lean) starts with Lean itself, using the kernel to check the required Mathlib, formal-conjectures and project bodies. It reads object files as data. [ReplayModules.txt](ReplayModules.txt) lists only module names. Its purpose is to avoid opening unused objects. The checker discovers the 146 proof modules independently, walks proof terms and types to find what they use and rejects any missing declaration. No table, inequality or theorem statement is taken from the list.

The order-93 witness group adds [General93Witness.lean](../General93Witness.lean) over `General94Floors`. The `links93` group proves the [stronger floor of 24](../General93Floor.lean) by the [link test](Order93Links.md). Both groups belong to phase 7 of the transitive replay. Run `python -B GenerateWitness93Links.py` to regenerate the cut hints in `General93Data.lean`. The build consumes the checked-in file directly. The [order-24 excess estimates](Order93.md) remain research calculations.

The order-94 run replayed **26,026 declarations** including **18,085 theorems** from 951 modules outside Lean. It took **7,811.6 seconds** at **7,330 MiB** peak private memory. This includes 21,911 upstream declarations from 813 dependencies and 4,115 distinct declarations in the seven study groups. The [order-94 checkpoint](../GeneralN_Checkpoint.md#order-94-after-d31d70ef05) records the standalone builds and all audit results.

The earlier cap-15 run from order 95 replayed **24,755 declarations** from 905 modules outside Lean in **5,567.2 seconds** at **7,133 MiB** peak private memory. Of these, 21,883 declarations came from 812 older dependencies. The remaining 2,872 distinct declarations came from the 93 proof modules. The [checkpoint](../GeneralN_Checkpoint.md#cached-imports-and-transitive-replay) records the separate build and audit measurements.

The original cap-14 run read 891 modules outside Lean. The kernel replayed 21,761 declarations from 809 dependencies and 2,346 distinct new declarations. This took **3,876.1 seconds** and peaked at **7,117 MiB** of private memory. The full import build peaked at 12,006 MiB. Run the checker from the repository root with the same toolchain and search path.

| Argument to `--run Cap14Research/ReplayClosure.lean` | Action |
|---|---|
| No argument | Use the module list and replay all required declarations. |
| `counts` | Use the module list and report the inventory only. |
| `inventory` | Discover dependencies from the import graph without using the list. Lines beginning with `input ` supply the list, after removing that prefix. |
| `full` | Discover as for `inventory`, then perform the same replay. |

The smoke test separately checks the definitions of H and the clique transversal number by reflexivity, along with direct consumers of the scalar and witness inequalities.

Run the independent computations from the repository root with assertions enabled. The replays were tested with Python 3.13.4.

```text
python -B ReplayCap14Direct.py
python -B GenerateOrderCap14CoreBand.py --check
python -B ReplayCap15Direct.py
python -B ReplayCap94.py
python -B ReplayWitness93.py
python -B ReplayWitness93Links.py
python -B ProbeCap14ScalarContact.py
python -B Cap14Research/contact/ProbeActiveScalar.py
python -B Cap14Research/contact/ProbeActiveScalarExamples.py
python -B Cap14Research/contact/CheckBudget.py
python -B Cap14Research/contact/CheckAverage.py
python -B Cap14Research/order/Verify54.py
python -B Cap14Research/order/Check60.py
python -B Cap14Research/density/MakeFamilies.py
python -B Cap14Research/density/intrinsic.py
python -B Cap14Research/density/intrinsic.py --ten
```

For a separate census for the original nine-position argument, compile `Cap14Research/order/heads54.cpp` with a C++17 compiler and assertions enabled. It checks 685, 1,155 and 137 graph types at orders seven to nine. Of these 1,977 types, 1,976 admit heads. The remaining one is the complete tripartite graph with three parts of size three. This census is independent of the Lean ten-position proof.

The first Python command re-evaluates the Lean constants, allowance maxima, prices, comparison lines, endpoint cases and all 2,376 order-67 arithmetic cases. The second repeats the unchanged 161,526-profile band scan. The third checks the cap-15 link bounds, prices, comparison floors, payment bonuses and endpoints. None of these commands is needed by Lean. See [the checkpoint](../GeneralN_Checkpoint.md) for the pinned build and axiom audit.

* [Initial repair and component analysis](../Cap14ScalarContactResearch.md) records the transfer criterion and failed supply bounds.
* [Two-cut precursor](contact/ActiveScalarContact.md) records an earlier calculation with extra hypotheses. Its histogram at I=53 satisfies relaxed balances but cannot be realized. The small examples test graph identities and have no noncolourable witness.
* [Initial witness search](../Cap14WitnessFloorResearch.md) explains the separate roles of order and excess and a necessary condition on the hypothetical (27,14) case.
* [Order at least 27](order/Order27.md) uses the exterior, prescribed colours and a finite nine-position head-map check with [two independent implementations](order/Manifest54.md).
* [Excess at least 16 given order at least 27](density/Density.md) examines local links and a prescribed two-edge path. The external computation covers seven eight-links, 61 nine-links and 882 ten-links.

The order and excess arguments have full Lean proofs. The scalar estimate admits separate proofs with and without the new intrinsic excess argument. The independent cap-14 proof of colourability uses only the older intrinsic floors.
