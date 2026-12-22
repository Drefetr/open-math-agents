# Order 67 · Simultaneous exchanges on the surviving streams

Research note, 19 December 2026. Baseline [77b22059c2](https://github.com/Drefetr/open-math-agents/tree/77b22059c2b9e90d04a87ac415368ad6e7c648fc/order67_unified_interval). The proof below uses the historical computer-assisted private-group inputs. The arithmetic is checked twice in Order67HallStreams.py. The new graph argument is not formalised in Lean.

## Result

Let G be a K₄-free graph on 67 vertices with no safe fourteen-set. Safe forbids ambient bare edges and triangles. Let A have size a from 25 to 29, minimum **induced** degree at least eight, and an exterior Y admitting a good colouring of its inherited marked edges. Let e be twice the number of ambient marked edges internal to A minus 8a, and let B count internal bare edges. Then the following bounds hold.

| a | e at most | Internal marked edges at most |
|---:|---:|---:|
|25|28|114|
|26|32|120|
|27|38|127|
|28|42|133|
|29|48|140|

This applies directly to the critical union support since the exterior has no critical witness. It also applies to the support of any individual critical witness in the interval, since its exterior has fewer than 25 lows. Every minimal witness is confined to lows. For either support, critical excess E is bounded by e. No purity of the exterior is required.

The latest order-24 exclusion at the baseline supersedes the original 23 populations and 852 ten profiles. I ran critical_transfer/replay25.sh. The regenerated input and both C++ checkers matched the pinned results, ending at zero states in round nine. This does not replay all historical dependencies. At H=42 there are now exactly 25 actives in the noncolourable branch. The new cut removes E=30. With the separate simultaneous_selection/transition/No14.md result and the earlier lower floor, the remaining candidate E values are 16,18,20,22,24,26,28. This list describes necessary arithmetic possibilities only.

## 1. Imported private-group bound

Use [Coverage.md](https://github.com/Drefetr/open-math-agents/blob/77b22059c2b9e90d04a87ac415368ad6e7c648fc/order67_unified_interval/inactive_recurrence/Coverage.md), including its private-group table, with the **whole** exterior Y. Put dᵥ = degree in G[A], σᵥ = 13 minus ambient degree, u = Σ σᵥ over A. Then Σ(dᵥ−8)=e+2B. Each v has 13−dᵥ−σᵥ exterior contacts.

For a safe set S in A of size d from 8 to 13, let c_S count exterior vertices reached, l count those met once via a marked edge, and w₂ sum the numbers of contacts clipped at two. Price S by

    X(S) = U w₂ + V(c_S − 2l/5).

This local X is unrelated to the project's pure-degree excess. Coverage gives a floor f(d). With z from 0 to the imported cap for d and q=67−a−z, take the minimum of

    U max(q,2q−C(d,z)) + V q.

Here C is the imported bound on private size plus the number of five-marked-single groups. For omitted indices use d min(5,14−d). The checker includes the exact constants. The floor follows by selecting independent marked singles at each anchor as in Coverage. Since the exterior admits a comparison graph, all its historical hypotheses concerning independence and private groups hold. Adding an anchor of internal degree p increases X by at most (U+V)(13−p). This also covers a marked singleton becoming a multiple.

## 2. Pricing the same exchange at both ends

Write Lᵥ=N(v) intersect A. This is safe, being part of a neighbourhood. Set rᵥ=X(Lᵥ)−f(dᵥ) ≥ 0. Suppose an exterior vertex y touches v by a bare edge and some other contacts of y can be adjoined simultaneously to Lᵥ while keeping it safe. For any such list of h new vertices of degrees p₁,…,pₕ,

    rᵥ ≥ f(dᵥ+h) − f(dᵥ) − (U+V)Σ(13−pᵢ).

Use the best nonnegative such bound divided by 13−dᵥ as the payment charged to the incidence vy. The divisor is positive at an incidence. Since there are at most that many incidences, the sum of payments is at most rᵥ. Different exterior vertices can propose different enlargements. Within one incidence we take a maximum, never a sum of incompatible choices.

For y with k contacts in A, let p be their sorted degrees, j the number via marked edges, D their degree sum, η the sum of multiplicities beyond one in their inner neighbourhoods, and T the sum beyond two. Let M count inner centres seeing a unique contact of y that is marked. The contribution to Σ X(Lᵥ) is precisely

    (U+V)D − loss,     loss = Vη + UT + (2V/5)M.

Bare contacts have no neighbours among the k positions. Hence η≥h=max(0,D−a+k−j). At most 2η marked incidences can be hidden at repeated positions, and at most η when j=1. Thus M is at least the positive part of the sum of the j smallest degrees minus these deductions. Substitution of h for η in this combined lower bound is safe since its slope is nonnegative.

**Two bare contacts.** The two endpoints are nonadjacent. With η=0 each can be adjoined to the other's inner neighbourhood. Crucially the same holds at η=1 unless an internal bare edge blocks it. One common neighbour cannot form a triangle with the new position and two old ones. If η≥2 simply charge 2V. This gives the minimum of the two endpoint payments summed and 2V.

At η=1 a blocked insertion requires an internal bare edge from one endpoint to the unique common neighbour. Charge up to V for that exterior vertex since η already pays V. Each internal bare edge has two ends with at most five exterior neighbours each, so reserving 10VB once covers every exception. In the second pass B=0.

**Three bare contacts when B=0.** All three are independent. Mark as blocked a pair whose inner neighbourhoods share at least two vertices. For a fixed endpoint both unblocked partners can be adjoined at once, since they are nonadjacent, each has at most one contact into the old neighbourhood, and there are no bare edges inside A. The payment uses the best of the allowed subsets.

Let g count blocked pairs. If no position belongs to all three neighbourhoods then η≥2g. With one triple position η≥2+g and T=1. With at least two, η≥4 and T≥2. Take the minimum of the resulting costs, imposing η≥h in each case and adding the payments for that same blocking pattern. Minimising over the eight patterns yields the bound used in the second pass. This is an application of simultaneous safe exchanges, not an assumption that all numerical link completions are realised.

## 3. Exact summation

For each price vector (U,V,p₈,…,p₁₂,R,t,c) the checker verifies two facts.

1. At y, loss plus its payments and the allocated exception credit is at least Σ pᵢ−R over its contacts (here pᵢ denotes a price indexed by degree). Internal degree 13 cannot be an endpoint of an exterior incidence. For k≥4 use η≥D−a and the elementary linear bound in the code.
2. At an inner vertex of degree d and slack σ,

       (13−d−σ)((U+V)d−p_d) + t(d−8) + sσ ≤ c+f(d).

Since Σ X(Lᵥ)=Σ f(dᵥ)+Σ rᵥ and the payments spend at most Σ rᵥ, summing and cancelling the shared incidences gives

    t e + (2t−10V)B + s u ≤ ac+(67−a)R.

This is the first pass. The second pass assumes B=0 and uses the three-contact improvement. All coefficients are integers.

| a | Pass | t | B coefficient | s | RHS |
|---:|---|---:|---:|---:|---:|
|25|pair|633|966|435|18903|
|26|pair|645|990|453|22350|
|27|pair|269|418|185|10623|
|28|pair|4845|7290|3309|219390|
|29|pair|213|306|144|10917|
|26|triple|603|B=0|411|20334|
|28|triple|429|B=0|285|18678|
|29|triple|222|B=0|150|10938|

At 26,28,29 the first-pass even maxima 34,44,50 each force B=0. Applying the second pass rules out each maximum. The second-pass inequalities must not be used with B positive. At a=25, E=28 implies e=28, B≤1 and u≤2. If B=1 then u=0. There are no extra internal marked edges outside the critical union at equality.

## 4. Replay and catalogue impact

Run python Order67HallStreams.py for the arithmetic. The second implementation enumerates exact Venn cells at two and three contacts and tests every choice of marked contacts, with a direct loss cutoff. To regenerate Order67HallExcluded.csv pass the path to the pinned order67_unified_interval directory as the sole argument. This verifies SHA-256 for both input tables.

| a | E eliminated | H represented | Groups | Records |
|---:|---:|---:|---:|---:|
|25|30|34–42|9|407|
|26|34|34–41|8|447|
|27|40|35–40|6|256|
|28|44|34–39|6|387|
|28|46|34–39|6|167|
|29|50|38|1|28|

The 36 groups and 1,692 records refer to integration/families.csv (706 groups and 150,065 records). They are not additional to every later agent cut. The 573 excluded reduced rows of inactive_recurrence/profiles.csv are a separate projection and must not be added. At H=42 the E=30 group has 56 records in the pinned family table.

For the next integration keep e, B and u as separate variables. The bound on e alone discards information. In particular a=25, E=28, B=1 forces every centre saturated, so the per-centre exchange test in Order67OverlapHall.md applies throughout A.

## 5. Slack projection

The same command writes Order67HallSlack.csv. For each reduced profile at a=25 through 29, test each set bit u of slack_mask against all nonnegative B satisfying

    K_min ≤ 5a − e − u − 2B ≤ K_max.

This is the cross-edge count by summing degrees. Require the first pass and, when B=0 and available, the second pass. Retain the bit if some B passes. Using the published extrema across all slack choices relaxes the support test, so remaining bits need not be feasible.

This removes 7,255 slack choices across 4,069 changed rows. Of these, 635 rows lose all choices, including the 573 already lost by the e cap alone. At H=42 the figures are 351 choices, 209 changed rows and 30 emptied rows. Of the latter, 28 have e=30. The other two have e=28 with D=31 and 32, requiring respectively u=3 and 4, both impossible. These counts are from profiles.csv only. Lowercase e need not equal E away from equality.
