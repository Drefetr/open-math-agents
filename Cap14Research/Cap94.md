# Literal cap fifteen at order 94

The new case is [`colourable_of_cap15_94`](../General94Direct.lean). Given a K₄-free graph on 94 vertices in which every safe set has at most 15 vertices, its marked edges admit a two-colouring with no monochromatic triangle. The proof never needs a numerical value of H, completion, retained links, signing, a contact hypothesis or an extra comparison hypothesis.

Combining this with [the previous orders](Cap15.md) gives `transversal_min_sixteen_from_94` for all n ≥ 94. The bound is τ(G) ≤ n − min(16,H(n)). It gives the full K₄-free target when H(n) ≤ 16. The separate result guaranteeing a safe set of size 16 starts at 99.

## The missing incidence constraint

Use the ambient bare and marked edges throughout. For any target set Y of size s, write a and q for the bare and marked degrees into Y and h and r for the degrees outside. For each vertex x write b = a+h and d = a+h+q+r. A two-step path through y has a first edge from x to y. Collect its contribution over all possible destinations in Y. After the deduction for unused bare columns, the two possible contributions of y are

    B(y) = 2a(y) − 2[a(y)=0]      for a bare first edge
    M(y) = 2a(y) + q(y)           for a marked first edge.

[`priced_paths`](../GeneralInactiveIncidence.lean) is the exact identity. At a source x outside Y the sum over its neighbours is at least 4(s−a−q)+q−bill(d,b) by the repair argument. Choose four integer reference values, one for each first-edge type and each location of y. Subtract the sum of those reference values from the requirement at x, and take the positive part. The resulting **demand** is at most the sum over neighbours of their individual positive contributions above the applicable reference. A vertex y can supply those contributions along just h(y) bare and r(y) marked edges to sources outside Y.

Thus total demand cannot exceed total supply. The positive part is taken *before* summing over sources, so a surplus elsewhere cannot pay for neighbours a source lacks. `demand_le_supply` works for every Y, any literal cap and any valid repair allowance. `inactive_incidence` specialises to the original active set with a lower bound on its size. The repair allowance is discharged by the existing `Direct15.covers` at cap 15.

For the [boundary example](../ReplayCap15Direct.py) take the bare references −2 inside and 4 outside, both marked references zero. No bare edge is internal to Y and no marked edge crosses the cut. Among outside vertices only the full-degree bare triples contribute above the reference. At s ≥ 24 the two full-degree types have the following bounds.

| Bare contacts a | Bare neighbours outside h | Demand at least | Supply | Required triple neighbours |
|---:|---:|---:|---:|---:|
| 2 | 13 | 10 | 0 | 5 |
| 3 | 12 | 12 | 24 | 6 |

Each triple contributes two units per outside neighbour. For D doubles and T triples this gives 5D + 6T ≤ 12T. In the proposed histogram the doubles alone need 210 contacts against 168 positions. Accounting for the triples' own requirements strengthens this to **294 required against 168 available**. [`five_twos_le_six_threes` and `histogram94_impossible`](../General94Contact.lean) make the row restrictions explicit. The final exclusion uses the general inequality over all row types, without imposing that histogram.

## A witness profile

For a minimal witness Q write q for its supported order and E for twice its number of edges minus 8q. Call a supported vertex of degree eight light. Every supported vertex has degree at least eight. The [profile](../General94Profile.lean) in a K₄-free cap-15 host of order at least 94 is

| q | ≤23 | 24 | 25 | 26–27 | ≥28 |
|---|---:|---:|---:|---:|---:|
| Lower bound on E | impossible | 24 | 20 | 18 | 16 |

The order-27 entry is deliberately rounded down for a nonincreasing profile. [`twenty_at_27`](../WitnessOrder/SmallDensity.lean) actually gives 20, ruling out the 27-vertex, 117-edge case at this cap.

### Selections and local responses

The small-support arguments transport the witness to 67 labels with isolated padding. The transport preserves its supported order, edges, degrees and criticality. It allows use of the existing link classification. No restriction on the ambient order is inferred from the padding.

* [`sixty_twelve`](../Prescription/Twelve.lean) extends the 60-edge lower bound for a critical prescription failure to at most 12 prescribed vertices. [`responds67`](../WitnessOrder/Response.lean) constructs a response to selecting each neighbour v of a centre x. It also excludes neighbourhood containment by copying a star colouring.
* If the centre is absent from the response, write A for its surviving neighbours in the original link H. The selected v is absent and each y in A satisfies 1 + deg(y,H∖A) ≤ deg_Q(y)−8. The twice-edge loss for Z = H∖A is at least 2|H| + 14|Z| + 2∑_{y∈Z}(deg_Q(y)−8) − 2e(Z). The subtraction corrects the double count within Z. When the centre survives, [`Kept`](../WitnessOrder/Drop.lean) retains a link of order at least eight.
* For an eight-link the centre cannot survive. [`eight_survives`](../WitnessOrder/Survival.lean) ensures A is nonempty in the sparse range. [`two_survive`](../WitnessOrder/SecondSurvivor.lean) ensures |A| ≥ 2 at most 107 edges. If only one survived, the seven lost vertices would span at most ten edges and have positive total excess by another selection. The loss plus the required 60 edges would exceed the budget.
* A source for a light x is a neighbour y of degree at least ten with at most deg_Q(y)−9 common light neighbours. A light vertex receiving this payment is called a client of y. [`Stable.boundary`](../WitnessOrder/Recipients.lean) makes every surviving position with an exit into Z a source. Summing over clients or over sources gives the same transfer. [The first density proof](../WitnessOrder/Density.lean) prices a ten at two and a higher source at three. It gives 2q < 3E through order 27 under the degree cap. [`ratio_eleven`](../WitnessOrder/SharpDensity.lean) prices a ten at one and a higher source at two. With at most 109 edges this gives 8q ≤ 11E in the sparse range and excludes E ≤ 18 when q = 25.

### Orders 23 and 24

The exterior argument already excludes q ≤ 22. [`envelope94`](../WitnessOrder/Exterior94.lean) bounds the total excess in each link as a function of its degree and the size of the exterior. For q = 23, at most 105 edges and maximum degree ten follow. If L vertices are light and T have degree ten, each light sees at least four tens, each nine at least three tens, and each ten at most three lights. Then

    4L ≤ 3T,   3(23−T) ≤ 10T,   E = 23+T−L,   11E+3T ≤ 299.

These are incompatible with even E. See [`no_order23`](../WitnessOrder/Order23.lean).

For q = 24 and E ≤ 22, the witness has at most 107 edges. The exterior excludes degrees above eleven. A ten has at most four clients and an eleven at most six. Charge seven per client at a ten and nine at an eleven.

The seven classified eight-links do **not** force a payment of 24 locally. [`weighted_checked`](../WitnessOrder/WeightedMasks.lean) checks every source mask of size at most three. With two sources allow two exits at both. With three allow two at one designated source and one at the others. A smaller payment would have to fit those limits. Four configurations survive, all on the last eight-link. In each one, selecting a particular source forces seven surviving positions. At most two of those positions can be sources and every survivor has degree at least nine. Every survivor of degree at least ten is a source. Thus at least five vertices have degree nine. Moreover three sources cannot all be tens by [`four_sources`](../WitnessOrder/FourTens.lean), so the payment is at least 23.

If fewer than five nines occur, each light gets at least 24, and summation gives 24q ≤ 26E. Otherwise each light gets at least 23. After scaling the payments by three, a nine has eight units left over in the inequality 69 ≤ 77(deg−8) plus receipts minus payments. Hence 69q + 40 ≤ 77E. Both possibilities exclude q = 24, E ≤ 22. The second has only two units to spare. See [`five_nines`, `sharp_eight_charge`](../WitnessOrder/SharpReceipts.lean) and [`ratio_thirteen`](../WitnessOrder/SharpDensity.lean).

## From a walk to two tagged comparison graphs

A failure of colourability gives [`profiled_walk`](../General94Walk.lean) on the actual host. Write s for the initial support size, E for the initial live energy, k+1 = j for the deletion length and p for the payment. Let B be the excess profile at s−k. Every nonterminal deletion loses at least one live vertex, so the last witness fits on at most s−k vertices. The choice rule is independent of B. Carrying B back through the payment induction gives

    s ≥ 24+k,      E ≥ B+8k,
    (24+k)(p−44j) + 2jM ≥ bonus(24,B,k).

Here A is twice the number of bare edges internal to the initial support and M is the initial reserve, equal to twice the bare deficit plus A. The same walk gives 2E ≤ M and twice the number of internal triangles at least 8s+16+8k.

For both terminal sides tag the remaining vertices of the original active set. Write I = s−j for their number, L for their degree sum in one side and R for twice the number of internal edges of the tags in that side. These tags can contain vertices that stopped being live before the last deletion. Write e for the unordered edge count. With subscripts indicating the two sides, the following inequalities hold simultaneously.

    2(e₀+e₁) + p + 2·credit = W
    2(L₀+L₁) + p + 16j ≤ 2(22s−E)
    R₀+R₁ + 16j ≤ 8s+E+2A

The first is [`raw_terminal_width`](../GeneralLower.lean), with nonnegative crossing credit. The second is [`walk_active_load`](../GeneralActiveLoad.lean). The third is [`walk_internal` and `inside_split`](../Cap94/Inside.lean). The selected vertex has at least eight marked neighbours in the current live set, so deletion removes both orientations of at least eight internal edges. Bare edges are present on both sides and marked edges on exactly one.

### Three rounds of deficiency with tags

[`Holds`](../Cap94/TaggedStep.lean) asserts

    Z + bI ≤ p₀ e + cL + tR.

The rates (p₀,b,c,t) are common to a layer. Z depends on the current order m. The first edge count is unordered, while R counts both directions. At any stage all independence bounds are on the current vertex set.

Remove the closed neighbourhood of each possible centre x in turn. Its d neighbours form an independent set, so d is at most the cap. A child has m−1−d vertices and independence cap one smaller. A tag u occurs in m−1−d(u) children. For any adjacent u,v the open neighbourhoods are disjoint and contain the opposite endpoints. Thus an oriented edge uv occurs in exactly m−d(u)−d(v) children. [`cut_children` and `tags_children`](../Cap94/Deficiency.lean) apply to the full edge set and its tagged restrictions.

The child bound is added to r−p₀′ copies of the child's ordinary floor, where primes denote the child rates. Another nonnegative coefficient w multiplies the current floor. The free coefficient h uses the identity that the total number of neighbours in the tags, summed over all vertices, equals L. For a vertex of degree d put a equal to the number of its neighbours in the tags and i equal to its membership indicator. Write K = Z′ + (r−p₀′)F′ for the blended child intercept. The [finite test](../Cap94/TaggedPrices.lean) requires

    2(Z−wF) ≤ m · [
        2(rd²+K+c′da) − (mr−p₀+w)d − 2ha
        + 2i(b′(m−1−d)+c′d(d−m)+t′a(2d−m)−b+(c+h)d+ta) ].

The right hand side is affine in a. [`balance_interp`](../Cap94/TaggedSum.lean) uses the endpoints 0,d. Summing the row inequalities and applying the child bounds gives the parent bound by `holds_step`. The constants are discovered by linear optimisation, rounded to integers, and Z is recomputed from the least permissible right hand side starting at the bottom. Lean checks the actual inequalities using the original edge floors, with no optimisation assumption.

For k = 0…8 the terminal order m is 93−k. Each certificate has one root, 16 rows at orders m−16…m−1 and 30 rows at orders m−31…m−2. The last children use the existing cap-12 floor. [`seeds_agree`](../Cap94/TaggedGraph.lean) ties the compact data to the existing cap-12 through cap-15 tables on the full reachable ranges. The graph argument is `Tagged.comparison_94`.

## Host price and final comparison

The [cut prices](../Cap94/CutPrices.lean) add the new incidence inequality, A and the summed exterior bound to the existing rank, reverse cut, hit and signed flow terms. For the exterior bound take **all** host edges induced on the active set. At each active vertex let d be the degree in this induced graph. Its neighbours have total excess at most

    ceiling(d) + 2s − 48,     ceiling(8…12) = 15,13,10,6,1 and zero above.

Summing those neighbour loads counts each vertex's excess d−8 exactly d times. [`sum_exterior`](../Cap94/CutBound.lean) adjusts for the reference support size used in a price. [`price_bound`](../Cap94/CutBound.lean) then gives an upper bound on a linear combination of W, M, A and E. The two signed flow sums vanish by symmetry. The remaining inequalities are used with nonnegative coefficients.

[`short_walk`](../Cap94/Gate.lean) uses prices with zero coefficients on W, M and A. At k ≥ 9 energy would be at least 88. At s = 32 and k ≥ 7 it would be at least 76. Triangle rank and the cut prices rule out both ranges. For each remaining pair (s,k), [`lower`](../Cap94/Endpoint.lean) adds the two tagged comparison bounds, substitutes the walk inequalities and eliminates p using the payment bound. Cross multiplication against the host upper bound leaves only nonnegative multiples of A, M−2E and E−(B+8k). [`incompatible` and `exclude`](../Cap94/Gate.lean) give the strict contradiction.

## Reproduction

Run `python -B ReplayCap94.py` at the repository root. The script reads the Lean data with the standard library. It checks the seven link shapes, 5,859 selection tests, the order-23 and order-24 degree counts, 423 comparison rows on all 93,708 integer degree and membership cases, 35 prices on 3,966 local patterns each, 63 depth checks and 601 endpoint comparisons. All host margins use exact fractions. The least depth slack is 11028/15625. The smallest endpoint margin is 4822988805201/18125000000000 at (s,k) = (33,5).

| k | Support sizes tested | Weakest support | Minimum width margin, rounded |
|---:|---:|---:|---:|
| 0 | 71 | 25 | 3.277657836 |
| 1 | 70 | 26 | 4.854774857 |
| 2 | 69 | 28 | 3.959495298 |
| 3 | 68 | 29 | 2.121761880 |
| 4 | 67 | 29 | 2.121831830 |
| 5 | 66 | 33 | 0.266095934 |
| 6 | 65 | 32 | 0.834327673 |
| 7 | 63 | 33 | 0.266228835 |
| 8 | 62 | 34 | 2.428991049 |

As a diagnostic at the weakest endpoint, set the new incidence coefficient to zero and recompute the two local maxima with the other prices fixed. The margin becomes −16.515614066. This measures the contribution in this certificate. It leaves open whether different prices might work without that constraint.

The Python replay is an independent cross-check. All proof dependencies are Lean declarations. The older `ReplayCap15Direct.py` preserves the diagnostic histogram, and `ReplayCap14Direct.py` includes the original 2,376 arithmetic cases at order 67.
