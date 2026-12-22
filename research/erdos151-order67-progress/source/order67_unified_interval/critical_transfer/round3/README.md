# Embedded order 25 has at most 111 edges

**Theorem under the historical inputs.** Let G be a K₄-free graph of order 67 with no safe fourteen-set and 33–43 highs. A safe set contains neither a bare edge nor a triangle. Every 25-set C with **internal marked minimum degree at least eight** has at most **111 internal marked edges**.

Every edge-minimal noncolourable marked subgraph Q on 25 nonisolated vertices thus has **108–111 edges**. The lower end uses [No14](../../simultaneous_selection/transition/No14.md) and its predecessors. The upper end combines this work with the concurrent contact theorem at 48cb507. At 111 edges Q contains all induced marked edges on C. Order 25 and the 42-high endpoint remain open.

[Interface.md](Interface.md) gives the numerical restrictions. [Cascade.md](Cascade.md) explains the separate population test. [Populations.csv](Populations.csv) lists the reasons and certificates for every population. The four remaining layers retain 9, 44, 86 and 120 degree populations in increasing edge order. These are fractional relaxations.

## A single witness or the union

Keep the ambient labels throughout. A bare edge lies in no triangle. Every open neighbourhood is safe, so ambient degree is at most thirteen. A high has at least six bare neighbours. Thus all members of C are original lows. For Q the minimum degree condition follows from the critical link bound. It also holds on a 25-vertex critical union.

Let Y be the other 42 vertices. They include at most nine original lows. Even after adjoining any two positions of C to Y, the inherited marked graph admits a good colouring, meaning a red/blue edge colouring without monochromatic triangles. Otherwise a minimal obstruction would lie on at most eleven lows, contradicting [RoundTwo](../RoundTwo.md). This works for each choice, including when other witnesses meet Y. Fix one colouring for all sets compared in one test. The comparison graph F of bare edges and one marked colour is triangle-free and each of its independent sets is safe.

Write M for the number of edges of Q and E_Q = 2M−200. Let E denote critical union excess and e induced marked excess on the support being tested. On a union of size 25 one has E_Q ≤ E ≤ e, with equality throughout at the old ceiling of 114 edges. On a larger union apply the bound to C separately. The entire union's E and induced excess can be larger.

## Proof of the ceiling

Write B for the number of bare edges inside C, Z = e+2B, and u for the sum of ambient degree deficits from thirteen over C. The sum of all exterior contact counts is 125−Z−u. Let N count exterior positions with at least three contacts. Suppose e ≥ 24.

1. **B ≤ 1.** The [concurrent contact theorem](../../pure_neighbourhoods/round3/Contact.md) bounds e by 24. Its [nine residual histograms](../../pure_neighbourhoods/round3/Contact.csv) at e = 24 have N ≤ 19. By [Seven](Seven.md) every safe seven in Y contains a vertex with at least three contacts. Applying R(3,7) ≤ 23 in F gives N ≥ 20.
2. **B = 2.** The strengthened payments below and [Bare](Bare.md) force Z = 28, u = 0 and N ≤ 19. The [two-edge restoration](TwoBare.md) gives contact floors 14 and 17 at seven and eight. Using these in [Two](Two.md) forces N ≥ 20. The crucial final step tests neighbourhoods of all one-contact vertices in the same comparison graph.
3. **B ≥ 3.** At three use the same prices with N ≥ 15 from [EightThree](../../inactive_recurrence/closure43/EightThree.md). At four or more the preliminary price alone suffices. See [Bare](Bare.md) for both deductions.

This proves e ≤ 22 by parity. The remainder derives the prices used at two and three bare edges and also gives an independent proof excluding 114 before importing the concurrent contact result.

## Private groups

Write J = G[C], d for degree in J, B for the number of internal bare edges, Z = e+2B and u for total ambient degree deficit on C. The preliminary row of [Prices](../../inactive_recurrence/closure43/Prices.md) gives

    607 Z + 397 u ≤ 17807 + 200 B.

Thus e ≥ 28 would force B = 0. First assume B = 0.

For a safe d-set S in C let c count exterior vertices reached, l count those reached exactly once via a marked edge, and w₂ sum the contact multiplicities clipped at two. Use the score

    X(S) = 30(w₂ + c) − 12l.

At each anchor split its marked singles into two independent sets. Put the larger into W with the unreached vertices of Y. Add the smaller to the private group of bare singles at this anchor. For a five-cycle discard one vertex before splitting. Such a partition exists since these marked singles induce a triangle-free graph of order at most five. A bare single at the anchor misses all its other singles. Write j and b for the total sizes of the first and second parts, and P for the number of original bare singles. At each nonempty marked group 5j ≥ 2l and 2j+b−l ≥ 1, with the variables restricted to that group.

Put q = c−j, z = 42−q. An F-independent set in W and any i groups extends safely by the other d−i anchors. No included single has a bare edge to a retained anchor. Two included positions seeing the same retained anchor are nonadjacent. The independence bound is thus 13−d+i and each private group has size at most min(5,14−d). Use the private-group bounds of [Coverage](../../inactive_recurrence/Coverage.md) for total group size, here P+b. Denote the table by C(d,z), using its default at smaller unlisted indices.

    c−2l/5 ≥ q
    w₂ = 2c−l−P ≥ max(q, 2q−C(d,z)) + [l>0].

The first alternative in the maximum uses w₂ ≥ c. Let f(d) be the minimum of q + max(q, 2q−C(d,z)). For d from eight through thirteen the values are 52, 63, 75, 84, 96, 113. Thus X(S) ≥ 30 f(d). Degree thirteen in J is impossible since its neighbourhood would need at least 71 exterior incidences with capacity 65.

## Three ways to pay for a shared contact

At v take S = N_J(v). Consider an exterior y with two or three mutually nonadjacent contacts including v. For another contact x of degree p in J let h be the codegree of v,x in J. At the incidence vy take the maximum of zero and the following gains, in units of 30.

1. **Enlarge S.** For any subset of partners with h ≤ 1, of size i ≤ 13−d, use f(d+i)−f(d)−2Σ(13−p). They are mutually nonadjacent so the enlargement is safe. Each added incidence raises X by at most 60, including when a marked singleton becomes a multiple.
2. **Enlarge W.** Put all t partners with h = 0 in W. Use the fresh comparison on Y together with these positions. They miss every anchor, so all private bounds hold at z+t. Recompute the floor using z+t in the table and the original q = 42−z. Use its increase over f(d).
3. **Enlarge a private group.** At d = 9 or 10, a partner x with h = 2 earns one unit. If l > 0 the split already pays it. Otherwise put x into the private group at one of the two common neighbours. Existing members miss x by bareness. Whenever this group is used its anchor is dropped, leaving x at most one retained contact, which is marked. No other included vertex sees a retained anchor. Use a comparison on Y with x. The enlarged group has size at most 14−d ≤ 5 by dropping its anchor and using independence in G. Thus P+1 ≤ C(d,z), and replacing C by C−1 raises the minimum by one at both degrees.

Multiply the best gain by 30/(13−d). The sum of all payments at v is at most X(S)−30 f(d) since there are at most 13−d exterior incidences. Each incidence only uses its best compatible choice.

## Shared intersections and summation

For exterior y with k contacts, j of them marked, let D be the sum of their internal degrees. Count the multiplicities with which the k internal neighbourhoods hit each position in C. Write η for D minus the size of the union, T for the total multiplicity above two, and m for the number of positions hit once via a marked contact. The contribution to the sum of X is precisely 60D minus

    loss = 30(η+T) + 12m.

At k = 2,3 and j ≤ 1 the contacts are independent. Then η+T is exactly the sum of their pair codegrees and at least D−25+k. Use the same intersection at both ends for all three payment rules. For j ≥ 2 the k−j bare contacts lie outside the union. Thus η ≥ max(0,D−25+k−j). At most 2η hits are at repeated positions, so m is at least the positive part of the sum of the smallest j degrees less 2η. The combined lower bound on the loss is nondecreasing in η.

Use p₈ = 25 and p₉ = p₁₀ = p₁₁ = p₁₂ = 55. Define surplus at y by

    loss + payments + 55 − sum of contact prices.

The lower bounds at k = 0,1,2,3 are 55,0,5,88. For k ≥ 4, use 30d−p_d ≥ 215 and η ≥ D−25 to get 215k−695, at least 165. [Cap.py](Cap.py) truncates individual intersections at three since larger ones allow no more payments. [AuditCap.py](AuditCap.py) instead enumerates exclusive Venn cells, using the loss alone at seven units or more. It also checks the private split and the marked cases.

For each root of degree d and ambient deficit σ the check gives

    (13−d−σ)(60d−p_d) + 665(d−8) + 455σ ≤ 715 + 30f(d).

There are 13−d−σ exterior incidences at that root. Summing and cancelling payments against excess score proves

    665Z + 455u + sum of surpluses ≤ 25·715 + 42·55 = 20185.

**Independent 114-edge check.** At Z ≥ 28 there is room for only 1565 surplus. For B = 0 let L count contact numbers at least four. Use the simultaneous triples argument of [Prices](../../inactive_recurrence/closure43/Prices.md) on all of Y. For each fixed position in C, the vertices with at most two contacts together with triples meeting this position contain no safe eight by [RestoreOne](../../inactive_recurrence/closure43/RestoreOne.md). The argument uses safety and contact counts alone. Thus at most 27 such vertices exist by R(3,8) ≤ 28 in F. Summing gives 3(N−L) ≤ 25(N−15) and therefore

    88(N−L) + 165L ≥ 1573 > 1565.

[Seven](Seven.md) gives another finish. [Dirty](Dirty.md) records the intermediate one-bare-edge result. For the final bound [Bare](Bare.md) extends the payments to B ≤ 3 and exploits the shared intersection constraints to limit the total exception cost to 120B.

## Replay and projections

From this directory use Bash, Python 3.11 with assertions enabled, GNU tools and GCC with C++17. Lean 4.33.1 is separate.

    bash replay.sh
    lean Cap.lean

The script runs [ReplayFrontier](../../hall/ReplayFrontier.py), compares [Removed.csv](Removed.csv), rechecks the preliminary price, repeats both concurrent contact checks, reproduces the new base and path searches and runs both implementations of the cascade and the rational certificate audit. The original order-transfer, private-group, restoration and local link inputs cited in the proofs are imported. Their historical replays are separate. [Cap.lean](Cap.lean) verifies arithmetic implications including the ceiling with explicit graph inequalities as hypotheses. The graph arguments and enumerations remain outside Lean.

The baseline is 35a58112dc83945441280707cd9e1dd2ca34ee56 plus Hall at 96fccb6. All three input digests in ReplayFrontier are unchanged. The successive bounds below replace only the cap on e at a = 25. Keys are (H,a,E), then D, then e and j. There is no filter on a stored optimum for B or u.

| e cap | Groups | States | Records | H = 42 states | H = 42 records |
|---:|---:|---:|---:|---:|---:|
| 28 | 390 | 6,551 | 39,502 | 220 | 727 |
| 26 | 385 | 6,501 | 38,995 | 219 | 720 |
| 24 | 379 | 6,404 | 38,273 | 194 | 570 |
| 22 | 372 | 6,271 | 37,522 | 162 | 400 |

The last step alone removes 133 states. [Projection.py](Projection.py) also intersects the final cut with the subsequent joint catalogue at dd46d39. This leaves 6,200 of 6,460 states. This cut has no effect on larger supports in the original 33-high join. No assumption of simultaneous attainability or conjecture about the existence of order 25 enters these counts.
