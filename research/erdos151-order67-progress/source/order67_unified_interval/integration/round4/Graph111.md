# Graph audit of the saturated 111-edge certificate

This checks the passage from an actual graph to [Verify.py](../../hall/edge111/Verify.py) at `124095dc99a4bf61074b1d602e31d0ffe993d799`. See the [original argument](../../hall/edge111/Order67Hall111.md) and [prices](../../hall/edge111/Prices.json). The inequalities below are necessary conditions. A row passing local checks need not extend to a graph.

## Inputs and scope

Start **after** the [saturation reduction](../../hall/edge111/Saturation/README.md). The simple K₄-free graph has maximum degree 13 and no safe fourteen. Bare means in no ambient triangle. Safety excludes both triangles and ambient bare edges, with all labels inherited. Inside the 25-set A there are 111 marked edges, three bare edges and minimum marked degree eight. Every active vertex has degree 13 in the host. Every edge meeting the 42-set Y outside A is bare.

Three older finite inputs are used here.

* The [private-group audit](../round3/Private.md) of [Coverage](../../inactive_recurrence/Coverage.md) bounds group totals in a triangle-free comparison graph. Its weaker cap 40 at eight anchors and base order 16 suffices.
* [EightThree](../../inactive_recurrence/closure43/EightThree.md) excludes a safe exterior eight all of whose vertices have at most two contacts in A. With the classical triangle-free Ramsey bound R(3,8) = 28 this leaves at most 27 such vertices.
* [TwoBare](../../active_contacts/round3/TwoBare.md) bounds a region of safe cap seven with at most two internal bare edges by 14 vertices.

These inputs are imported. This note gives a graph proof of their applicability and the reduction to the rational certificate. There is no Lean proof of this step here.

Write Lᵥ for the neighbourhood of v inside A and dᵥ for its size, including bᵥ bare neighbours. The link is safe by K₄-freeness and the triangles through v. We have b ≤ d−8 and t = 13−d neighbours in Y. In fact d ≤ 12. For a link of size 13 every exterior vertex must meet it and at most one per anchor can be a singleton hit. Otherwise the unhit vertex, or two singleton hits replacing their shared anchor, yield a safe fourteen. Thus at least 84−13 = 71 crossing incidences are needed from those anchors, exceeding 13·5. Consequently all divisors t are positive. Also Σ(d−8) = 28 and Σt = 97.

## What an enlarged group must satisfy

For a safe d-set S in A let q count vertices in Y meeting S, P count those meeting it once, and W = 3q−P. This equals q plus total hits clipped at two. The 42−q unhit vertices form a base, and the P singletons form d groups by anchor. Each group is independent by bareness. In Y an independent set from the base and any i groups has size at most 13−d+i because it can be augmented by all other anchors.

Suppose we add s vertices to the base and a vertices to the groups **without** counting them in W. To use the imported bound, the comparison graph must still be triangle-free, the groups independent of size at most min(5,14−d), and the same independence inequality must hold for every choice of groups. Then with C the imported cap at base order 42−q+s, we have P+a ≤ C and

    W ≥ q + max(q, 2q−C+a).

Minimise over the permitted base orders to obtain F(d,s,a), called `floor` in the verifier. The base floors f(d) = F(d,0,0) are 52,63,75,84,96,113. There are no marked singleton corrections for pure Y.

Fix a row y in Y with k = 2 or 3 contacts in A, and one contact v. All these contacts are independent since y is pure. At S = Lᵥ classify another contact x using h = |S ∩ Lₓ|.

* At h = 0, or h = 1 with x's spoke marked, add x to the base.
* At h = 1 with x's spoke bare, add x to the group of that anchor. At h = 2 and bₓ ≤ 1, choose the anchor of the bare spoke if present and either anchor otherwise. Use these group additions only when the anchor count is at least nine.
* Discard all other opportunities.

The first kind sees at most one anchor by a marked edge. The second kind has this property after dropping its group's anchor. It misses all old members of that group since their spokes to the dropped anchor are bare. Even when several additions use the same group they are mutually independent. The host induced on the comparison positions is triangle-free since the additions are independent and all other vertices are pure. In any independent selection the old members miss every retained anchor, each new one sees at most one by a marked edge, and the retained anchors are safe. Thus augmentation works simultaneously. Dropping just one group's anchor bounds its size by 14−d, which implies the required five for d ≥ 9. At eight anchors only the old groups are used and each anchor has at most five exterior neighbours.

### Moving base candidates to the anchors

One may instead adjoin i of the first kind to S, retaining only the second kind for group additions. The enlarged anchor set stays safe and those group additions miss every new anchor, so the preceding proof applies afresh. Let T list the exterior degrees of the new anchors. Their combined score increase is at most

    2 ΣT − max(i−1, max(T)−(14−d−i)).

Indeed the shared y saves at least i−1 units compared with charging two per hit. Separately, put any one new anchor last. All its hits except at most 14−d−i final singletons meet an already hit vertex and save at least one each. These savings may overlap, which explains the maximum. Taking the i smallest eligible degrees is a permissible choice. The resulting lower bound on W is F(d+i,0,a) minus this increase. The verifier takes the strongest of these bounds and the direct enlargement, then subtracts f(d) to obtain a gain g ≤ rᵥ = W(Lᵥ)−f(dᵥ).

At d = 8 with two eligible partners each of exterior degree five, assume W ≤ 56. Adding both to the base forces q ≥ 27. At q = 27 the base has size 17 and cap 21, so W ≥ 60. Thus q = 28 and all hits are single. Now insert both as anchors. The ten-anchor floor 75 forces equality in W′ ≤ 56+20−1. The common y was unhit since the contacts are independent. It consumes the only unit of saving, so the other eight hits are distinct and previously unhit. Hence q′ = 37. At base size five the ten-anchor cap 35 gives W′ ≥ 111−35 = 76, impossible. This justifies 57 without a stronger size-16 cap.

### Distinct partners from different rows

At v take any subset of the **distinct** partners from two-contact rows with h = 0. There are at most t ≤ 5. They miss S but may be adjacent. Inject them into the five-cycle, keeping all bare edges and just those marked edges on cycle pairs. Keep the edges on Y and between Y and the partners. This comparison graph has no triangle, since a triangle would be entirely marked and the cycle is triangle-free. An independent selection is safe since the omitted marked pairs also lie in a triangle-free graph, the complement of the cycle. The partners miss all anchors, so the old group argument still works. For any guaranteed number s of distinct partners use F(d,s,0)−f(d) as a lower bound on rᵥ. No gain from repeated copies is added to it.

## Row prices and blocks

Let N count rows with k ≥ 3, so N ≥ 15. For each y let mᵥ count its contacts in Lᵥ. Put ℓ = Σᵥ((mᵥ−1)₊+(mᵥ−2)₊). Then Σᵥ W(Lᵥ) = 2Σᵥ dᵥtᵥ−Σᵧℓᵧ. At k ≤ 3 the loss is the sum of the pair intersections, as a triple cell costs three. At k ≥ 4 it is at least Σd−25+k since the links miss all k contacts. Use p = (1,2,2,3/2,−7) for d = 8 through 12. With g zero outside the exchange tests, the raw row cost is

    2 − (11/4)[k≥3] − Σp + ℓ + Σ(g/t).

After adding the nonnegative incidence remainders (rᵥ−gᵥᵧ)/tᵥ, the total is 43−11N/4 by t(2d−p)+22(d−8)−f(d) = 23. This uses exactly t incidences at each v. Even overlapping exchanges are valid because every individual g bounds the same rᵥ from below.

For loss at least nine and k = 2,3 the verifier weakens the loss to nine and ignores gains and blocks. It retains the bare-endpoint bit on twos. Otherwise it enumerates pair intersections h and the common triple cell τ (zero for twos). Union size is Σd−ℓ+τ ≤ 25−k, and the portion of each link shared with others has size Σh−τ over its incident pairs. A blocked unit intersection means the **partner's** spoke is bare. At τ = 0, distinct blocked pairs using one partner consume distinct bare spokes there. At τ > 0 it suffices to require positive bare degree there. Contact bare degrees sum to at most three since no internal bare edge can have both endpoints among the contacts.

A doubly blocked unit intersection uses two bare spokes at one common neighbour. The four possible bare graphs and allowances are as follows. Each allowance raises both the cost and the budget. The exterior price tests check that adjusted costs are nonnegative.

* A matching permits no such pair.
* A two-edge path plus a disjoint edge permits only its two path leaves. Allow 3/4 for a two, one for a three with Σd−ℓ = 22 and 1/4 for any other three. One leaf has at most four exterior incidences, so four units suffice initially.
* On a three-edge path the possible pairs are disjoint, each containing one internal vertex and one leaf. Each internal vertex has at most three exterior incidences, so 1/2 per affected row costs at most three.
* On a star only the leaves can be paired. If all three leaf pairs had h = 1, their links would cover at least 27−3+1 = 25 vertices while missing all three leaves. Thus all eligible pairs share a fixed leaf and one unit per affected row costs at most four. Two blocks in a single triple use all three leaves. The checker accepts both sums two and three of bare degrees over the **union** of blocked endpoints in the star, and pays once for that row. There is no assumption that the third intersection is a unit.

Since d−p ≥ 7, a k ≥ 4 row costs at least 8k−23−11/4 ≥ 25/4, exceeding the entire adjusted budget ≤ 23/4. Also N ≥ 18 would give negative budget. Hence k ≤ 3 and N ∈ {15,16,17} before using any sharper allowance or multiplicity rule.

## Which partners can repeat

Call k ≤ 2 cheap. Their graph is triangle-free with independence number at most seven by EightThree. Every vertex of Y therefore has at most seven cheap neighbours. An independent six in Y misses a subset of A with safe cap seven. Deleting an endpoint of a remaining bare edge if necessary and applying TwoBare bounds the missed set by 15, or by 14 if a bare endpoint was reached. Thus the six must reach at least ten actives, or eleven if it reaches a bare endpoint.

Any independent cheap pair extends to six cheap vertices since at least 25−2−14 = 9 others avoid it and R(3,4) = 9. Rows through a common active are independent. Two singletons there would therefore reach at most 1+8 = 9 actives after extension. A singleton and a two or two copies of the same two reach at most 2+8 = 10, excluding a bare endpoint in either case.

At N = 15 any independent cheap triple extends to six cheap vertices. Of its at most 21 incidences into cheap vertices, at most 15 are private, since the private neighbours of each root together with the other two roots are independent. Their neighbourhood union has size at most (21+15)/2 = 18. At least 27−3−18 = 6 remain, enough by R(3,3) = 6. Thus each triple through v must reach at least four actives, or five with a bare endpoint. Such a triple can reach at most four, with equality requiring three twos with distinct partners. This applies to every triple when v sees at least three cheap rows.

At N = 16 three copies of the same two would leave at least five cheap vertices avoiding them. An independent three there yields at most 2+6 = 8 actives in total. Otherwise exactly five remain and induce a five-cycle. Indeed their maximum degree is two by triangle-freeness and independence number two, and the complement has the same property. In all Y at least 42−3−3·11 = 6 others avoid the copies. A sixth sees at most two cycle vertices and hence misses an independent pair on the cycle. Together the six reach at most 2+3+2+2 = 9, also impossible.

For z flagged zero-intersection twos at v this proves z distinct partners if every two involves a bare endpoint, or if N = 15 and there are at least three twos. Otherwise at N ≤ 16 use ⌈z/2⌉, and at N = 17 use one when z > 0. These are precisely the cases used in the centre test.

## The tighter two-edge-path allowance at N = 15

Only four affected rows could cost more than three. They share the two path leaves x and z, so any three of them are independent. Let c count the cheap roots among those three. Each cheap root has at most 8−c private cheap neighbours and each other root at most 7−c, by adjoining the other cheap roots. There are at most 21−2c private incidences and 21 incidences in total. The union of cheap neighbourhoods has size at most 21−c. At least 27−c−(21−c) = 6 cheap vertices outside the roots avoid them, yielding an independent three. The original triple must therefore reach five actives since it reaches bare endpoints. Varying the triple shows that all four rows have distinct third contacts.

All four third contacts lie in R = A outside x,z and both their links. At a full-price row the union formula gives 22+τ ≤ 22, so its links cover every noncontact. Its third contact is therefore adjacent to every other member of R. Three full-price rows would form a four-clique with the fourth contact. The total in this case is at most 2+2/4, and with at most three affected rows it is at most three. This proves the improved allowance without applying it to the earlier k ≥ 4 test.

## Summing the certificate

Each real centre list occurs among the multisets tested after grouping by singleton, two, zero-intersection two and bare-endpoint two flags. Replacing costs by within-category minima can only lower the left side. At fixed list the cost increases with r, so the maximum of the individual gains and the distinct-partner floor suffices. This maximum is among the tested thresholds. The row inequalities upper-bound the same sum of incidence prices used in the centre lower bounds, with the remainders added on both sides.

For j empty rows the contact and population equations give N−13−2j ones and 55−2N+j twos. The local coefficient of twos is used once per **incidence** in the centre inequality. See the check below for the conversion to row counts.

Let n₂ = 55−2N+j. The literal sum of the centre inequalities has **2n₂** copies of `a[5]`. The published final dot product uses n₂ copies. It is a valid weakening because every supplied `a[5]` is nonnegative. This sign must be checked if prices change. For a minimal illustration, one two-contact row on x and z contributes one local count at each of x and z. When N = 15 and the bare graph is a star, the two contributions total 1/2 and the published aggregate retains 1/4.

From the order67_unified_interval directory, run `python3 -B integration/round4/Local111.py` for the [independent arithmetic check](Local111.py), including this sign and both sums. The following exact differences subtract the budget 43−11N/4−2j plus the shape allowance from the centre lower bound. Entries in each list start at j = 0 and include every feasible j in increasing order. Shape numbers 0,1,2,3 mean matching, two-edge path plus edge, three-edge path, star.

| N | Shape | a[5] | Published gap | Gap with both incidences |
|---:|---:|---:|---|---|
| 15 | 0 | 5/24 | 71/24, 14/3 | 49/6, 121/12 |
| 15 | 1 | 5/24 | 1/3, 49/24 | 133/24, 179/24 |
| 15 | 2 | 1/4 | 1/2, 9/4 | 27/4, 35/4 |
| 15 | 3 | 1/4 | 1/20, 9/5 | 63/10, 83/10 |
| 16 | 0 | 3/28 | 115/28, 40/7 | 46/7, 58/7 |
| 16 | 1 | 17/156 | 5/52, 133/78 | 203/78, 337/78 |
| 16 | 2 | 13/68 | 67/68, 91/34 | 183/34, 247/34 |
| 16 | 3 | 7/36 | 23/36, 7/3 | 46/9, 7 |
| 17 | 0 | 0 | 19/4, 25/4, 31/4 | 19/4, 25/4, 31/4 |
| 17 | 1 | 0 | 1, 5/2, 4 | 1, 5/2, 4 |
| 17 | 2 | 0 | 9/4, 15/4, 21/4 | 9/4, 15/4, 21/4 |
| 17 | 3 | 0 | 1, 5/2, 4 | 1, 5/2, 4 |

The published minimum is 29/5−23/4 = 1/20. Keeping both incidences yields minimum 1 and even allows four units for the two-edge path at N = 15, since 133/24−1 > 0. Thus the sharpened allowance has a separate graph proof but is dispensable in the full sum.

There is a second check on the N = 15 case. The N = 16 proof against three identical twos works whenever there are at least 26 cheap vertices, and its other centre requirements are just the cheap-pair exclusions. Its row inequalities are independent of N. Thus one can use the N = 16 prices at N = 15 with both incidences and the ordinary allowances 0,4,3,4. The gaps at j = 0 are 4, 1/26, 107/34 and 26/9. Each grows with j by 2−2a[4]+2a[5] > 0. This also avoids needing the stronger distinct-partner rule at N = 15.

Together with the checked row and centre inequalities, strict positivity rules out the saturated instance. Through the preceding reduction and historical e ≤ 22, the induced bound becomes e ≤ 20 at reduced H = 42, hence E_Q ≤ E ≤ e ≤ 20 on this support. No statement here removes any e = 20 histogram or rules out the entire high count.
