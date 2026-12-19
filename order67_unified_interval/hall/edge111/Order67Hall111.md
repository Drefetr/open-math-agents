# Order 67 · Excluding 111 marked edges at the saturated 42-high endpoint

## Scope and result

In the historical reduced noncolourable branch at H = 42, the 25 active vertices induce **at most 110 marked edges**. This is a computer-assisted deduction from the historical inputs and the preceding saturation reduction. It bounds induced e, hence also critical-union E and every individual witness on this support. It does not exclude H = 42 or establish this ceiling on arbitrary supports with a mixed exterior.

The new argument starts with the following conditional instance. The graph is K₄-free with no safe fourteen. An edge is bare if it lies in no triangle, and marked otherwise. Safe means no bare edge and no triangle, using ambient labels. The 25-set A has minimum internal marked degree eight, 111 internal marked edges and three internal bare edges. All its vertices have ambient degree 13. Every edge incident with the remaining 42 vertices Y is bare. The proof below rules out this instance.

The reduction to this instance is in Saturation/README.md, including the reliance on the previous e ≤ 22, histogram and restoration work. The pinned project tree is [95cc41ee344d](https://github.com/Drefetr/open-math-agents/tree/95cc41ee344db883dd0df5703cc002fd8fe27acd/order67_unified_interval). Paths below are relative to that tree. The new finite check is independent of an LP solver. It has no Lean formalisation here.

## 1. Count all 25 neighbourhoods together

For v in A put Lᵥ = N(v) ∩ A, dᵥ = |Lᵥ|, bᵥ its internal bare degree, and tᵥ = 13−dᵥ its number of exterior neighbours. We have 8 ≤ d ≤ 12 by the local degree bound in critical_transfer/round3/Local.md, b ≤ d−8, Σ(d−8) = 28 and Σt = 97. For y in Y its k contacts in A are independent. Let N count k ≥ 3. By inactive_recurrence/closure43/EightThree.md, N ≥ 15. Call the other 42−N vertices cheap. Their induced triangle-free graph has independence number at most seven. Every vertex of Y therefore has at most seven cheap neighbours.

For safe anchors S in A, put q equal to the number of exterior vertices hit and w equal to the total hits clipped at two per exterior vertex. Write W = q+w. For d = |S| from 8 to 13 the floor f(d) is respectively 52,63,75,84,96,113. Write rᵥ = W(Lᵥ)−f(dᵥ).

Here is the precise private-group input from inactive_recurrence/Coverage.md and the audit in integration/round3/Private.md. The unhit set has order z = 42−q. Singleton hits form independent groups indexed by their anchor. An independent selection from the unhit set and i groups has size at most 13−d+i by retaining the other anchors. The table gives maximum z and caps C on the total group size, starting at maximum z and descending. Elsewhere use d min(5,14−d).

| d | Maximum z | Successive caps |
|---|---:|---|
|8|17|21, 40|
|9|13|18, 26, 30|
|10|8|24, 30, 33, 35|
|11|5|22, 26|
|12|2|24|
|13|0|13|

Let f(d,u,a) be the minimum of q + max(q,2q−C+a) using the cap at z+u and requiring z+u within range. This applies if we add u positions to the unhit set and a positions to private groups without changing the score being measured. Indeed w = 2q minus the original singleton count. We use only the weaker cap 40 at (8,16).

## 2. A common exchange test

Fix y with two or three contacts. At each contact v use Lᵥ as anchors. For another contact x let h = |Lᵥ ∩ Lₓ|.

* A free partner has h = 0 or h = 1 with the edge from x to the common neighbour marked.
* A private partner has h = 1 with that edge bare, or h = 2 and bₓ ≤ 1.
* Leave the other partners unused.

All partners are independent. Free partners can enter the unhit comparison simultaneously. Each sees at most one anchor, by a marked edge if present. Assign each private partner to a common anchor, choosing the bare edge when present. Dropping that anchor leaves at most one retained contact and it is marked. The new member misses the old group by bareness of the old spokes. No triangle arises with a retained anchor because the new positions are independent and every original comparison position in the selection misses all retained anchors. The comparison graph on Y and the added positions is triangle-free since edges incident with Y are bare. The enlarged groups are independent and have size at most 14−d by dropping their anchor. Only add private members at d ≥ 9, ensuring the bound five as well. This proves the simultaneous comparison with u free and a private partners.

One may instead adjoin i free partners to the anchors themselves, taking the i smallest exterior degrees. The private partners still qualify since they miss the new anchors. Write T for the chosen exterior degrees. The increase of W is at most

    2 ΣT − max(i−1, max(T)−(14−d−i)).

The common y saves at least i−1. Each chosen anchor has at most 14−d−i private hits in the enlarged set, and each of its nonprivate hits saves at least one relative to the naive count, considered for that anchor alone. Take the maximum of these savings. Use f(d+i,0,a) for the enlarged set. Take the best resulting lower bound on rᵥ and the preceding comparison, giving the integer gain gᵥᵧ in Verify.py.

One refinement avoids relying on a stronger order-16 private-group input. At d = 8 with two free partners of exterior degree five each, W ≥ 57. Otherwise the two unhit additions force q ≥ 28, since z+2 = 17 would cap the private total at 21. Thus W ≤ 56 forces q = w = 28 and every hit is single. Adjoining both partners gives W′ ≤ 75 and equality is necessary. Exactly one unit is lost, at the common y. All other new hits must be distinct and previously unhit. Hence q′ = 37, z′ = 5, where the ten-anchor cap 35 forces W′ ≥ 76.

Across different two-contact y at v, count distinct partners with h = 0. All enter the unhit comparison together, even if adjacent. On at most five such positions colour the marked edges by a restriction of the five-cycle and its complement. Keep one colour and all bare edges. This graph together with Y is triangle-free and independent sets are safe. Thus rᵥ ≥ f(d,number distinct,0)−f(d). This last constraint makes the checks at different y interact.

## 3. The price identity and the three bare edges

Give each incidence price p(d) = 1,2,2,3/2,−7 at degrees 8 through 12. Direct substitution gives

    t(2d−p(d)) + 22(d−8) − f(d) = 23.

For each y and active centre v let m be the number of y's contacts in Lᵥ. Sum (m−1)₊ + (m−2)₊ over v to obtain loss ℓᵧ. Then Σ W(Lᵥ) = 2 Σ dt − Σ ℓᵧ. For two or three contacts the loss is exactly the sum of pair codegrees h. For k ≥ 4 the union fits in 25−k positions so ℓ ≥ Σ d−25+k.

Put g = 0 outside k = 2,3. The row cost is

    cᵧ = 2 − (11/4)[k≥3] − Σ p(d) + ℓᵧ + Σ gᵥᵧ/tᵥ.

The sum of all row costs and all incidence remainders (rᵥ−gᵥᵧ)/tᵥ is **43−11N/4**. This follows from the preceding identities and 25·23 + 42·2 − 22·28 = 43. A zero-contact row costs two.

A doubly blocked pair has h = 1 and both spokes to the common neighbour bare. No other row needs a discount. Use the following allowances added to c, also added on the budget side. The checker verifies nonnegativity after allowances. The bare graph has just four possible shapes.

* Matching. No allowance.
* Two-edge path and a separate edge. Only the path leaves can form the pair. Allow 3/4 at k = 2. At k = 3 allow one if ℓ = Σ d−22 and 1/4 otherwise. Total at most four by the exterior degree of a leaf. At N = 15 the total improves to three after ruling out k ≥ 4, as proved below.
* Three-edge path. Each possible pair contains one of the two internal vertices of the path. Each such vertex has at most three exterior slots. Allow 1/2 per affected row, at most three in total.
* Three-edge star. At most two of the three leaf pairs can have h = 1. Otherwise the three links have union at least 27−3+1 = 25 but miss all three leaves. The eligible pairs share a leaf, so allowing one per affected row costs at most four.

A triple with two doubly blocked pairs can occur only with the star. In a three-edge path the two eligible pairs are disjoint. In a star two pairs use all three leaves. The third pair might have larger intersection. In that event the single shared leaf still controls the allowance and the two blocks must be treated together.

Since d−p ≥ 7, a k ≥ 4 row costs at least 8k−23−11/4 ≥ 25/4. This exceeds the entire adjusted budget at N ≥ 15, which is at most 23/4. Also N ≥ 18 makes the adjusted budget negative. Thus k ≤ 3 and N is 15,16 or 17.

## 4. Simultaneous restrictions on cheap positions

Any independent exterior six reaches at least ten different actives. The missed set has safe cap seven, and deleting one endpoint of one bare edge reduces it to at most two bare edges. Apply active_contacts/round3/TwoBare.md to obtain order at most 15 before deletion. If any bare endpoint is reached the missed set already has at most two bare edges, so the six must reach at least eleven.

Any independent pair of cheap vertices extends to six cheap vertices. At least 25−2−14 = 9 cheap positions remain avoiding both, so use R(3,4) = 9. Consequently two one-contact rows cannot occur at the same centre. A singleton together with a two-contact row through the same centre cannot involve a bare endpoint. Two copies of a two-contact row involving a bare endpoint are impossible for the same reason.

For an independent triple of cheap vertices the union of their cheap neighbourhoods has size at most 18. Indeed each root has at most five private cheap neighbours since those neighbours together with the other two roots are independent and cheap. Total incidence is at most 21, giving the bound (21+15)/2. Thus at N = 15 at least six cheap positions remain, containing an independent three. At any centre seeing at least three cheap rows every such triple must therefore reach at least four actives, or five if it reaches a bare endpoint. This forces all those rows to be twos with distinct partners and no bare endpoints.

At N = 16 three copies of one two-contact row are impossible. At least five cheap positions remain avoiding the triple. An independent three there would reach at most eight actives together with the copies. Otherwise there are exactly five such positions inducing a five-cycle. At least 42−3−3·11 = 6 exterior vertices avoid the triple, since each copy has exterior degree at most eleven. A sixth position misses an independent pair on the cycle by triangle-freeness. These three additions reach at most 2+2+3 further actives, again too few. At N = 17 no general multiplicity bound is used.

For the improved allowance on the two-edge path at N = 15, suppose four affected rows share the path leaves x,z. Any three are independent by bareness. If c of the three are cheap, the sum of their degrees into cheap positions is at most 21. Each cheap root has at most 8−c private cheap neighbours, and each other root at most 7−c, by adjoining the other cheap roots. Thus the union has size at most 21−c. At least six cheap vertices avoid the triple and extend it by an independent three. Hence the original triple must reach at least five actives since it hits bare endpoints. All four rows must be threes with distinct third contacts.

Put R = A outside the two leaves and their two links. All four third contacts belong to R. At an affected row with full allowance the three links cover all 22 noncontacts, since loss equals the union lower bound. Its third contact sees every other member of R. Three such contacts and a fourth position of R would form a four-clique. Thus at most two allowances are full and the total is at most 5/2 in this case. With at most three affected rows the bound three is immediate.

## 5. Checking the rational certificate

Run `python3 Verify.py` with assertions enabled. Prices.json gives rational incidence values for each combination of N and bare shape, in the order just listed starting at zero. Values were found by linear programming. Verification uses only the Python standard library and checks the inequalities directly. Replay.txt lists N, shape, exterior constraints, centre tests, lower bound, budget and gap at zero empty rows.

The incidence key is (d,b,k,g,flag). For twos flag adds one for h = 0 and two if either contact has positive b. Flag five overrides this for members of a doubly blocked pair. Other flags are zero. For loss at least nine use g = 0 and suppress the zero-intersection flag, retaining the bare-endpoint bit for twos. Such a row needs no allowance. Dropping exchange options is conservative.

For each exterior row the sum of its incidence values is at most adjusted cost. Verify.py enumerates the actual pair intersections and triple cell. In particular, different blocked unit intersections at a contact must use distinct bare edges unless the triple cell is nonempty. The union has size Σd−ℓ plus the triple cell. The check allows additional impossible patterns. It retains the minimum cost for identical lists of keys.

At each active centre, add (r−g)/t to each incidence value. The sum must be at least

    a[b] + a[4]·number of ones + a[5]·number of twos + a[6]·(d−8).

The unused eighth coefficient is zero. The verifier checks every multiset of t incidence categories, minimising within each category at fixed r. It suffices to test r at the maximum of the individual gains and the distinct-partner lower bound, since increasing r only increases the sum for a fixed list. All these thresholds are included. With h flagged zero intersections from two-contact rows, we use h distinct partners if all twos involve bare endpoints, or if N = 15 and there are at least three twos. Otherwise use at least ceil(h/2) at N ≤ 16 and one if h is positive at N = 17.

Summing over the 25 centres gives a lower bound for the adjusted budget after removing empty rows. For j empty rows there are N−13−2j ones and 55−2N+j twos by the contact sum. Every nonnegative possibility is checked. The gaps at j = 0 are below. Additional empty rows only increase them.

| Bare graph | N = 15 | N = 16 | N = 17 |
|---|---:|---:|---:|
| Three disjoint edges | 71/24 | 115/28 | 19/4 |
| Two-edge path and edge | 1/3 | 5/52 | 1 |
| Three-edge path | 1/2 | 67/68 | 9/4 |
| Star | **1/20** | 23/36 | 1 |

In the closest case the centre sum forces at least 29/5 against at most 23/4. All gaps are positive, proving the contradiction.

## 6. Catalogue impact and limits

Run `python3 Impact.py /path/to/order67_unified_interval/integration/round3/v3/Hist42.csv.gz` on the pinned input. It checks the input hash, applies the preceding saturation filters and removes all four surviving e = 22 histograms, one at each critical excess. At reduced H = 42 this leaves 112 states, 217 records, 16,322 histograms and 345,800 histogram/X pairs. E = 16,18,20 retain respectively 42,39,31 states. The reduced projection becomes 6,001 states if all other H are held fixed. The twelve histograms at X−E = 63 persist.

Saturation/ includes the preceding reduction and its own replay instructions. The argument depends on the historical graph inputs identified above, including the private-group and safe-six theorems. The present replay checks the new finite inequalities and the catalogue update. It does not reprove every imported theorem. No exclusion of the entire 42-high endpoint follows.
