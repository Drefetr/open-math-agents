# Order 67 · Cross edges between restored groups and the 111-edge layer

Baseline [95cc41ee344d](https://github.com/Drefetr/open-math-agents/tree/95cc41ee344db883dd0df5703cc002fd8fe27acd/order67_unified_interval). All references below are relative to order67_unified_interval. Work in the historical noncolourable reduction. A has 25 vertices with minimum internal marked degree eight. Write e for twice the number of internal marked edges minus 200, B for the internal bare count, u for the sum of ambient degree shortfalls from thirteen, and K=125−e−2B−u. Y is the 42-vertex complement. We use e≤22 from critical_transfer/round3 and its historical dependencies.

**Result.** At reduced H=42, induced e=22 forces B=3, u=0, K=97, c=0 and D=22. All 42 highs are pure and all 25 active vertices have ambient degree 13. At critical E=22 the integrated lower bound on X rises to 90. The remaining pure case is open. This is a computer-assisted argument conditional on the cited inputs.

## Charging bare edges at their actual endpoints

For B≤3 write d for induced degree, b for internal bare degree at one vertex, Z=e+2B. Let k be a vertex's number of contacts with A. Let N count exterior vertices with k≥3, k₀ count those with none and J=Σ(k−3)₊. Then

    660Z + 450u + 60k₀ + 78N + 72J ≤ 19770 + 102B.

Use the coverage function and simultaneous payments of critical_transfer/round3/README.md and Bare.md. For d=8,…,12 price each incidence at

    p(d,b) = p₀(d) − 51b/(13−d),     p₀ = (30,60,60,45,−200).

At local slack σ, with f from Cap.py, the internal inequalities are

    (13−d−σ)(60d−p) + 660(d−8) − 51b + 450σ ≤ 690 + 30f(d).

At an exterior vertex the loss plus all its payments, plus 60 minus the total price of its incidences, is at least 60,0,0,78 for k=0,1,2,3. For k≥4 the union bound gives 210k−690 ≥ 78+72(k−3). Slack.py verifies these inequalities with exact rational arithmetic. In the two and three contact tests, b sums to at most B, as no neighbourhood can contain both ends of a bare edge. With at most one marked contact the contacts are independent, so use the imported shared-intersection payments after undoing their old prices. With more marked contacts use the monotone loss lower bound from Cap.py. No new exchange assumption is needed. Summation cancels the incidence prices and uses Σb=2B, with 25·690+42·60=19770.

At e=22 and B=3, the imported EightThree bound N≥15 gives 450u≤426. Hence u=0. Moreover 60k₀+78N+72J≤1596. This is independent of the restoration search below.

## Testing a safe exterior eight at B=2

By inactive_recurrence/round3/RestoreExtra.md the only way to have fewer than 18 contacts is exactly 17 bare contacts with distinct endpoints. Write F for the eight missed vertices, b for the bare edges inside F (zero or one). F has safe cap five. Group the 17 private vertices by their unique label in the eight. Each group is independent by bareness. Discard at most 2−b private vertices to remove every bare edge outside F in A. The remaining groups have at least 15+b vertices.

Apply the exact base, mask and pair tests from inactive_recurrence/closure43/RestoreOne.cpp. A group member is encoded by its neighbourhood in F. Each group has at most three retained members. Select pairs and triples contributing exactly 7+b units above one per group, ignoring singletons. This is possible by trimming. Profiles.cpp specialises the imported search to order eight with this lower target. Isomorphism checks fix the possible bare pair setwise. Maximum-degree deletion outside the bare endpoints generates all base graphs. The search orders groups by cost, allows repetition, and memoizes pair compatibility. It tests the neighbour excess bounds 14,13,12,10,4 at degrees 8 through 12 from critical_transfer/round3/Local.md. Partial degrees give lower bounds on excess and upper bounds on the permitted sum, so early rejection is safe.

### A simultaneous edge requirement

The imported pair test only asks whether *some* cross edge could obstruct a given safe extension. Keep the actual edges as common variables across all those tests. Select t≥4 members in two groups, using both. For each safe (8−t)-set S in F that meets every selected mask independently, the six remaining labels, S and the t members form fourteen positions. There is no bare edge on this set. A triangle must use a cross edge ij and a common neighbour in S. Eligibility of ij requires its full mask intersection to be independent by K₄-freeness. This yields a disjunction of eligible edges for each S.

Cross.py branches on one edge of each unsatisfied disjunction. Reject a forced four-clique, including a triangle of private vertices with a common base neighbour. The sum of positive partial degree excesses over eight cannot exceed 22+2b, since outside F the retained vertices see no retained bare edges and the marked excess budget is 22. For base vertices apply the local neighbour bound again, including the newly forced excess of private neighbours. All rejections persist on adding edges. Every real graph would follow a branch by choosing one of its own edges. No actual completion is inferred from passing a test.

## Transfer

The search is empty. Every safe exterior eight at B=2 costs at least 18. Apply active_contacts/round3/Weighted.md with the safe five through eight floors (6,11,14,18). Weights.cpp changes only the eight floor for this case. The minimum clipped total is 100 and therefore e+u≤21. In particular e=22 is impossible at B=2. Use the v3 histogram masks only at reduced H=42. At larger supports the argument gives no restriction on the excess of the whole union.

## A second price for marked contacts

For a vertex of Y with k contacts, j marked, write D for their internal degree sum in this paragraph only, and L for the sum on marked contacts. Write η for D minus union size and T for multiplicity beyond two. The count of single marked hits is at least L−2η. Thus the loss alone is at least

    30η + 30T + 12(L−2η) ≥ 6(D−25+k−j) + 12L + 30T.

A bare contact is adjacent to none of the contacts so the union has size at most 25−k+j. Each marked position pays 18d−p≥102 and each other position pays 6d−p≥−6. After subtracting prices and adding 60 the result is at least 102j−90. Thus we may replace 72J in the first inequality by the sum of (102j−168)₊. This is an alternative price. Do not add both charges at one vertex.

For reduced H=42 let m count mixed highs, c the marked cut size. Only mixed highs carry marked contacts, so this extra charge is at least max(0,102c−168m). At e=22, B=3 we have 426 available after N≥15. By the imported peeling and tightness bound in inactive_recurrence/closure43/Prices.md, m>0 requires c≥3m+2. Then 138m+204≤426. Consequently m≤1, and m=1 forces c=5. In that case the only mixed high has all five marked neighbours in A. Their induced graph is a five-cycle, since it is triangle-free and a bipartite link permits a signing of just the spokes. This leaves N≤16 before the following refinement.


## Excluding the single mixed high

Assume c=5, so the unique mixed vertex y has precisely five contacts, all marked. The previous calculation leaves at most 426−342=84 units after reserving 78 per k≥3 and the marked price at y. Every other exterior vertex is pure. At each exterior incidence with an active vertex of type (d,b), require an additional payment

    f(d,b) = F(b)/(13−d),   F(0)=0, F(1)=27/2, F(2)=60, F(3)=90.

This is a lower bound on the surplus with the existing prices. Distinguish those neighbours of y that have type (9,0). At each such active vertex all the payments used in the two- and three-contact tests can use divisor three instead of four. Its incidence with y is unused in these tests. Thus at a pure exterior vertex of k≥2 ask also for 5/2 per distinguished contact. These additional demands are simultaneous.

* At y use 18d−p−102≥f. At any type other than (9,0) the difference after the fee exceeds three.
* At k=1 use 60−p≥f. At k≥4 use the union estimate 30d−p≥210+f−11b/2 and Σb≤3 at the exterior vertex. After reserving 78 the remaining 210k−690−78 covers 33/2+5k/2.
* For k=2,3, Spokes.py enumerates the exclusive Venn cells, all possible distinguished subsets and every subset of potentially blocked unit intersections. It imports the payment function from critical_transfer/round3/AuditCap.py scaled by 60. Pure contacts are mutually nonadjacent. The loss in units of 30 is the pair-only cell sum plus three times the triple cell. At nine or more units the bound follows from p+f≤60. For the remaining cases, the union fits in the 25−k noncontact positions. Where the triple cell is empty, blocking different unit intersections at a given partner consumes distinct bare edges. Otherwise allow every unit block at any partner with positive b. The same private credits and enlargement rules as in Bare.md apply. A distinguished contact earns 4/3 of its previous payment. All tests use exact fractions.

There are 996 pair and 35,636 triple tests. The only two exceptions, differing by the distinguished flag, have types (9,0),(9,1),(9,1), pair-only cells (2,2,1), no triple cell, and both directions blocked on the last pair. The distinguished bonus still holds. In a true exception the last two vertices have a unique common neighbour and both edges to it are bare. Consequently both are leaves at the same centre of the three-edge bare graph. Only their fees may be lost.

Since u=0, each active vertex supplies all 13−d incidences. A matching of three bare edges therefore contributes at least 6·27/2=81. A two-edge path and a separate edge contribute at least 60+27=87 even ignoring both path leaves. A three-edge path contributes at least 120 from its two centres. A three-edge star contributes at least 90. A triangle of bare edges is impossible. This exhausts all shapes.

The budget of 84 thus forces a matching and leaves at most three units. Every neighbour of y has type (9,0) by the strict fee test. Together these five vertices have fifteen further incidences. At most one of them can be at k≥2, by the 5/2 bonus.

At k≥4 on a pure vertex the unused margin is at least 72−33/2−5·4/2>3. A zero costs 60, and N≥16 would cost 78 more. Thus N=15, no zeros and no pure k≥4. The contact sum K=97 leaves exactly four singletons, since 5+14·3+2·27−97=4. At least eleven of the fifteen incidences therefore earn the bonus, a contradiction.

## Catalogue result and verification

The v3 projection already confines e=22 at H=42 to B=2 or 3. Combining the two arguments leaves B=3 and only D=22. Apply the marked price to all other B≤3 entries, using N≥15, and the K≥100 bound to all B=2 entries. Impact.py uses the actual histogram keys in v3, avoiding rejection based on a single minimizing assignment.

| E | States | Records | Histograms | X range |
|---:|---:|---:|---:|---:|
|16|42|116|12,726|79–139|
|18|39|72|3,182|81–139|
|20|31|32|417|83–137|
|22|1|1|1|90–129|

This leaves 113 states, 221 records, 16,326 histograms and 345,960 histogram/X pairs. The twelve tight X−E=63 histograms survive. The full target X−E≤62 has not been established. Keeping other H unchanged gives 6,002 states in the reduced projection. There is no new exclusion of a whole high count.

Run `bash Replay.sh /path/to/order67_unified_interval` with the pinned checkout, Python 3.11+ and GNU C++17, assertions enabled. Profiles.cpp uses the order-eight base search from RestoreOne.cpp. The zero-bare base search has 75 classes and emits 3,090 candidates. Cross.py removes 749 by the base check and 2,341 by branching. For one bare edge all 1,348 classes are eliminated before branching. The original run used overlapping batches covering indices 1–562, 563, 564–940, 941–1182, 1183–1316 and 1317–1348. The default driver covers the whole range. Weights.cpp uses the inherited weighted recursion. No independent Lean formalisation or replay of the entire historical chain is claimed.
