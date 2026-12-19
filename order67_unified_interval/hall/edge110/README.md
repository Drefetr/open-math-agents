# Reduced H = 42 · The 110-edge layer

Baseline fd4733e, following hall/edge111. Work in the same historical noncolourable reduction. At induced e = 20 the active set A has 25 vertices and 110 marked edges. Write B for its internal bare edges, u for total ambient degree shortfall on A, K = 105−2B−u for cut size, c = D−20−u for marked cut size and m for the number of mixed highs. The 42 vertices outside A form Y. All references are relative to order67_unified_interval.

**Partial result.** B ≤ 4. For B ≤ 2 the exterior is pure. For B = 4 we must have u ≤ 1. The 110-edge case remains open. These statements use the v3 catalogue and historical inputs, with no assumption that the 111-edge saturation identities persist.

## Extending the price to B = 5

Use the coverage score and payments in critical_transfer/round3/README.md and Bare.md with the endpoint prices in hall/edge111/Saturation/README.md. The first loop of Check110.py verifies the same local inequalities through B = 5, allowing b up to d−8 with d ≤ 12. At any exterior vertex no two active contacts can be the ends of a bare edge, so their b sum is at most B. For two and three independent contacts the code checks the original shared-intersection payments with the wider bare budget. At two or more marked contacts the loss bound alone suffices. Thus the total available after summing is

    C = 19770 + 102B − 660(20+2B) − 450u.

For a vertex of Y let k count its active contacts and j its marked active contacts. Its charge includes loss, paid exchanges, and 60 less its summed incidence prices. The floors for k = 0,1,2,3 are 60,0,0,78. At k ≥ 4 the original union estimate gives 210k−690. At k = 4 the marked-degree refinement below strengthens 150 to at least 156 for every j. Thus each vertex pays at least 78(k−2). At B = 5 this would require 78(11−u) ≤ 480−450u, impossible. At B = 4 it requires 78(13−u) ≤ 1698−450u, so u ≤ 1. The v3 input already has B ≤ 5.

## Retaining the marked-degree information

Let D' and L be the internal degree sums of the contacts and marked contacts respectively. Their active neighbourhood union has size at most U = 25−k+j for j ≥ 2 and at most 25−k otherwise. Every contact via a bare edge is isolated among the contacts. Put h = max(0,D'−U). The score loss is at least

    30h + 30 max(0,D'−2U) + 12 max(0,L−2h).

Indeed the true union deficit η is at least h, the multiplicity above two is at least D'−2U and the number of marked single hits is at least L−2η. The expression is nondecreasing in η. Add 60 and subtract the prices. Relax all degrees above nine to nine and ignore endpoint deductions. This can only lower the result since nine has maximal price and the loss is monotone. Enumerate the numbers of eights of either kind, taking the maximum of the resulting minimum and the preceding general floors. Call this lower bound cost(k,j).

A mixed high of total marked degree p in {5,6,7} has j ≥ p−m+1 and j ≤ k ≤ j+13−p. The catalogue fields m5,m6,m7 count these degrees. For each listed (s,t) subtract s(k−2)+t[k≥3] from the cost. Pure remainders are nonnegative by direct verification. Minimise the mixed remainders by dynamic programming at fixed total j = c. Add s(K−84) and t times the guaranteed number of k ≥ 3, using 15 at B ≤ 3 by inactive_recurrence/closure43/EightThree.md and zero otherwise. Each such lower bound must fit C.

## Simultaneous exterior populations

Use active_contacts/round3/Weighted.md and its triangle-free comparison graph. Weights110.cpp adapts the same recursion with the following lower bounds on total contacts for independent sets of sizes five through eight.

| B | Five | Six | Seven | Eight |
|---|---:|---:|---:|---:|
| 2 | 6 | 11 | 14 | 18 |
| 3 | 4 | 10 | 11 | 17 |

The first row uses the stronger eight from hall/edge111/Saturation. In the second, delete three bare endpoints from the missed set for five and use pure_neighbourhoods/five/Nineteen.md. For six delete one then apply active_contacts/round3/TwoBare.md. For seven delete two then use the one-bare order-12 bound of pure_neighbourhoods/five/Caps.md. For eight use inactive_recurrence/round3/RestoreExtra.md. At most 13 vertices have zero weight by R(3,5), at most 17 have weight at most one by R(3,6), and at most 27 have weight at most two by R(3,8). The recursion uses only weights zero through three, placing larger vertices in a separate class clipped at four.

Let H' be the clipped total, L' the count in the last class and R = K−H'. Then J = Σ(k−3)₊ = L'+R. Exclude negative R or positive R with no last class. The nine B = 2 profiles through 101 give J ≤ 1, so c ≤ 3m+1. Mixed highs require c ≥ 3m+2 by inactive_recurrence/closure43/Prices.md. Thus B = 2 forces purity. B ≤ 1 already has this property in the input. The 313 profiles through 99 for B = 3 give J ≤ 6.

If exactly 27 cheap vertices (k ≤ 2) include six with k ≤ 1, three of those six are independent in the comparison graph. Their cheap neighbourhood union has order at most 18 by the private-neighbour argument in hall/edge111/Order67Hall111.md. Six remaining cheap vertices give another independent three avoiding the first. The resulting six cost at most nine, impossible.

Finally charge every exterior vertex a baseline of 60,0,0,78 or 270+240(k−4) for k = 0,1,2,3 or ≥4 respectively. This is verified for pure vertices. For mixed vertices retain the signed difference between cost(k,j) and baseline. The second dynamic program minimises these differences at fixed total marked cut, count of mixed k ≥ 4 and mixed overflow above four. The last two must fit L' and R respectively. Dropping other compatibility restrictions only weakens the test. No assumption that differences are positive is made.

## Replay and projection

Run `python3 -B Check110.py /path/to/order67_unified_interval output.csv` with assertions enabled, Python 3.10+ and GNU C++17. Compare stdout with Replay.txt and the CSV with Survivors.csv. The script hashes the pinned v3 input and restricts only induced e = 20. Counts refer to necessary conditions and do not certify any surviving graph.

| B | Prior histograms | Remaining |
|---|---:|---:|
| 0 | 3 | 3 |
| 1 | 6 | 6 |
| 2 | 160 | 6 |
| 3 | 771 | 372 |
| 4 | 312 | 201 |
| 5 | 6 | 0 |

All three critical excesses retain 196 histograms and 26 distinct D values each, with D ≤ 46. The 97 to 78 state reduction applies within this layer. A state supported at smaller induced excess must be kept in the full projection. No Lean formalisation is claimed.
