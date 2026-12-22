# A marked singleton exchange at 109 edges

Use the [setting of this directory](README.md) and the private tables in [Private](../../integration/round3/Private.md). Write d and b for degree and bare degree within J at a centre v, T = 13−d, σ for its ambient deficit, and u = Σσ. The total cut is K = 107−2B−u. We have 8 ≤ d ≤ 12 and b ≤ d−8. The new part is a guaranteed payment from an extra partner that meets the anchor set in a single marked edge, even if other marked singles interfere.

## Scoring

Use [the round-three score and exchanges](../../critical_transfer/round3/README.md). For a safe anchor set of size d let c count exterior vertices hit, w count incidences clipped to two per high and l count marked singletons. The score is 30(c+w)−αl with α = 12. When exactly two mixed highs exist, use α = 15 as in [MixedGraph](../edge110/round4/three_bare/MixedGraph.md). When there is only one, use the separate eligible-hit score below.

The private table C(d,z) and the floor f(d) are implemented in coverage. For each anchor split its marked singles into independent parts of sizes i and b' as in the round-three proof, discarding one on a five-cycle if needed. Keep the first part with the unhit set W and the second with the private bare singles. Use a triangle-free comparison on the exterior plus up to two active partners, possible by the order floor. A comparison-independent set on W plus any s groups extends by the other d−s anchors. Only positions in W can see retained anchors, and selections seeing the same retained anchor are independent there. The group bound and table therefore apply. The old inequality gives score at least 30f(d), with at least 30 extra if any marked singles occur. At two mixed highs the larger independent part always contains at least half the marked singles. Adding an anchor increases score by at most 60 per new contact.

## New payment

At S = N_J(v) take one partner x outside S and v with a single neighbour a in S, by a marked edge. Suppose d ≥ 9. We claim the score on S exceeds its floor by at least **72**.

Let l now count marked singles at a alone. Form the original split at the other anchors. At a choose i original marked singles for W and b' others for the private group. Optionally add x to W, indicated by δ. In that case require x to miss all i choices. It has no other contact with S. Let j be the number of original marked singles selected for W over all anchors, z = 42−c+j+δ, q = 42+δ−z. The score is at least

    30(q+i+max(q+i,2q+2i+b'−l−C(d,z)))−αl.

Indeed c=q+j, the other groups satisfy 30i' ≥ αl' and 2i'+b''−l' ≥ 0, and w ≥ c. The second bound on w follows by subtracting original bare and marked singles from 2c, using the private bound on bare singles plus all second parts. The enlarged comparison uses Y and x if needed. Neither x nor any other selected position can create a triangle at a retained anchor. Private group sizes are bounded by 14−d ≤ 5 and by the original exterior slots.

The following choices (l,i,b',δ) suffice.

* With zero or one use (0,0,0,1) or (1,0,1,1).
* With two nonadjacent use (2,2,0,0). With two adjacent x misses one by K₄-freeness at a, giving (2,1,1,1).
* With three use (3,2,1,0). With four the triangle-free graph is bipartite. Use (4,2,2,0) or (4,3,1,0).
* With five and an independent triple use (5,3,1,0), discarding one. Otherwise there is a five-cycle. The neighbours of x on it are independent, so at least three miss x. Choose two nonadjacent among those and a nonadjacent pair among the other three for (5,2,2,1).

The function check_split checks the displayed bound at all z with q+i ≤ 42. It even uses α = 15 whenever l ≤ 2. For a sole mixed high y use the score in [Mixed](../edge110/round4/four_bare/Mixed.md), putting eligible y into W. The host on Y and x is triangle-free, so an independent selection cannot contain both x and an adjacent y. The partner may always join W in this comparison, giving 30 times the one-extra-position floor increase, namely 90.

## Combining payments

Use each centre's best lower bound on its surplus separately at each incidence, divided by T. This fits since there are T−σ incidences. At k = 2,3 contacts of a high with at most one marked contact they are mutually nonadjacent. The function pay takes the maximum of the original zero-intersection, safe enlargement and private payments and the new payment when there is a unique eligible free partner. In particular the private payment at d = 9,10 works at intersection one or at intersection two with partner bare degree at most one. If a marked single occurs it already pays 30. Otherwise drop the anchor with a bare spoke if present, and adjoin the partner to its private group as in [Bare](../../critical_transfer/round3/Bare.md). The sole mixed variant uses the same argument on pure incidences as in Mixed.

For degrees 8 through 12 use prices (30,60,60,45,−200) less λb/T. Check (r,λ) = (66,0),(72,18),(78,30). The centre inequality is

    (T−σ)(60d−price)+660(d−8)−λb+450σ ≤ 690+30f(d).

At a high charge 60 plus score loss from the naive 60 per incidence into neighbourhoods, plus payments, minus contact prices. Summing gives a budget of 7890−(1320−2λ)B−450u, using Σ(d−8)=18+2B and Σb=2B.

At independent pairs and triples the loss is at least 30 times the pair intersection sum, counting a triple cell three times. The enumeration in independent allows every intersection sum below seven. Larger sums pay at least 210 before prices. The union must fit in 25−k. If a positive triple cell cannot fit, distinct blocked unit intersections consume distinct bare spokes at a partner. A unit intersection cannot be blocked both ways by the disjoint-neighbourhood argument in [Pure](../edge110/round4/four_bare/Pure.md) part 2. These tests verify floors 60,0,0,r through k = 3 at zero or one marked contact.

With j marked contacts let D' be the internal degree sum of contacts and L the sum at marked contacts. Put U = 25−k+j if j ≥ 2, otherwise 25−k. The union misses every bare contact and also the sole marked contact when j = 1. With h=max(0,D'−U) a lower loss bound is

    30(h+max(0,D'−2U))+α max(0,L−2h).

The actual union deficit is at least h and at most twice that actual deficit hits can be at nonsingleton positions. The formula is nondecreasing in the deficit since α ≤ 15. The second term inside the parentheses counts hits beyond two. The costs function maximises the price at each degree sum ignoring bare deductions, then checks both lower bounds r(k−2) and r[k≥3].

## Mixed slots and the last two-high case

Each mixed high of marked degree p has j between max(0,p−m+1) and p when there are m mixed highs. Its total k is between j and j+13−p. The marked cut sums to D−18−u. For either baseline subtract it locally and minimise the mixed remainder by dp. Restore the summed baseline using K or the lower bound of fifteen positions with k ≥ 3 at B ≤ 4 from [Restore](../edge110/round4/four_bare/Restore.md). At B ≥ 5 use zero for this latter lower bound. The sole mixed case adds 300 by the odd cycle in Mixed. Its k ≥ 5 means no partner payments are used at that high.

With exactly two mixed highs, a degree-five mixed y with j = 4 has the other mixed high on its marked link. That link is triangle-free and nonbipartite by the signing reduction, hence a five-cycle. Removing the other high leaves an induced path on four active contacts. At each path end v, y has exactly one hit on N_J(v), necessarily marked. Any further common neighbour with v would also be marked and on the link. Thus v has surplus at least 30. The incidence vy pays **nothing from that surplus** in the raw bound because k ≥ 4. Therefore at least 30/T ≥ 6 remains unused for that incidence, giving 12 more in total. Even when two such claims share a centre, each concerns a distinct unpaid slot, so they sum. The pure case instead uses the separate unscaled calculation in README.

These checks transfer the published tables and graph arguments. The script verifies the new numerical inequalities, without redoing their historical dependencies.
