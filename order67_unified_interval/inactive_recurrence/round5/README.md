# Simultaneous restoration excludes reduced H = 34

**Conditional computer-assisted result.** In the historical completed reduced noncolourable order-67 branch, H is at least **35**. Together with the imported upper endpoint the reduced interval is 35–42. No change to an original lower endpoint follows by reversing the signing reduction. In particular this argument does not use the original H₀ = 33 route.

Work in the ambient K₄-free host of maximum degree 13, with no safe fourteen. Safe forbids a triangle or an ambient bare edge. Marked edges are the edges in ambient triangles. Under restriction all labels are inherited. The [reduction](../../integration/MiddleAudit.md) gives diameter two and no nonempty partial signing giving both signs in every triangle touched. We invoke these only on the reduced host. See the [round-four ledger](../../integration/round4/Dependencies.md) and the [reconciled ledger](../../integration/round5/Dependencies.md). All numerical deductions below are necessary conditions, with no realization claim. None of the new graph arguments or price files is Lean-checked.

## Replay and transfer

Use an LF checkout with Python 3.11 or 3.12, Bash and coreutils, with assertions enabled. From order67_unified_interval run

```sh
bash inactive_recurrence/round5/replay.sh
```

[Replay.py](Replay.py) replays the host tests, all price inequalities, the finite coverage checks and the output comparisons using the standard library. The optional last cross-stream comparison is [Compare.py](Compare.py). For the standalone result use just `python3 -B inactive_recurrence/round5/Replay.py`. Add `--write` to regenerate the six derived CSV files. [Inputs.sha256](Inputs.sha256) covers the direct historical code and census inputs. The finite sign and small-link checks run again. Older graph theorems, link classifications, Ramsey edge floors and the baseline projection are imported, with their original verification boundaries.

* Comparison commit `96ac27ea986b23e75eeb0a1afb66978af37bc26c` supplies [Groups4](../../integration/round4/Groups4.csv), [Reduced](../../integration/round4/Reduced.csv.gz) and the [order-25 witness bound](../../critical_transfer/round4/README.md). The later [path argument](../../path_boundary/Endpoint42.md) concerns the other endpoint.
* The new full masks are from `a8771a7acce99e79ac9a86644ead35d28e379d36`, integration/round5/Records.csv.gz, SHA-256 `d99a09674a3ced60cc2b40b3579a7a87ee19eac2a7b04dc547f459a0381e2091`. [Baseline.csv.gz](Baseline.csv.gz) is its header and precisely the lines starting with `34,` or `35,` in that order, pinned uncompressed in [Verify.py](Verify.py). This avoids a circular input if integration advances. At 34 we also check the full key set, extrema and legacy near bits directly against round four. See [Wide](../../integration/round5/Wide.md) for the fixed-X calculation.
* Agent 6 should ingest **[Records.csv](Records.csv)** on domain `record`, key **(H,a,E,D,e,j)**. Input equals the nonzero reconciled retained mask before specialist intersections. Decimal bit X is permission at X. Intersect the returned retained mask with the current mask on a key match. Leave unlisted keys unchanged. A zero deletes the record. The certificate column identifies the applicable chains below. The field j records the historical greedy deletion length. It need not be the guaranteed hitting size. No holes are filled from extrema.
* [High.csv](High.csv) is a subproof only. [Slots.csv](Slots.csv) expands mixed counts at 34 after the preliminary boundary tests. [End.csv](End.csv) gives exact integer bounds at the last leaf partition. [Next.csv](Next.csv) retains m at 35. [Cheapest.csv](Cheapest.csv) gives one minimum-X aggregate incidence table per surviving group of the **standalone** 35 test. [Counts.csv](Counts.csv) records the full stage totals. Prices found in floating point are supplied as compressed JSON. Only integer verification of the stored prices is required. The SciPy search drivers are optional and may find other valid prices.

## Counts

A state uses (H,a,E,D), a group (H,a,E). On 25 active vertices every individual witness spans and has at least 109 edges, so E = 16 disappears. The subsequent proof uses the actual induced marked excess e, including noncritical edges.

| H = 34 stage | States | Groups | Records | Record/X pairs |
|---|---:|---:|---:|---:|
| Comparison |253|29|772|3666|
| Order-25 floor |241|28|739|3448|
| Simultaneous restoration |0|0|0|0|

| a | r | Input states | Groups | Records | Pairs | Retained records |
|---:|---:|---:|---:|---:|---:|---:|
|33|0|73|7|278|1497|0|
|32|1|29|4|78|323|0|
|31|2|9|2|17|46|0|
|30|3|19|2|48|195|0|
|29|4|22|2|66|271|0|
|28|5|24|2|73|305|0|
|27|6|27|4|78|356|0|
|26|7|28|3|84|387|0|
|25|8|10|2|17|68|0|

The [order-26 certificate](../../critical_transfer/round5/README.md) at `9a2465aff04ac32228340ddceea796bad216accf` independently removes 83 of the 84 order-26 records at H = 34. All 84 are covered here without using that removal.

## One incidence table

Write A for the support of the union of all minimal witnesses Q, I for the r = 67−H−a inactive lows, M for the m mixed highs and Y for the H−m pure highs. Put C = A ∪ I ∪ M, n = |C|. A high has bare degree at least six. Let b,h be bare and marked degrees and w = 2b+h. Diameter gives total degree at least six. A positive marked link is triangle-free and nonbipartite by the signing argument on its spokes. Thus h ≥ 5 in C, h ≥ 8 on A and h ≤ 7 on M. Every marked edge stays in C. For y in Y put p = |N(y) ∩ C|, t = b−p. For v in C put R equal to its bare degree into C and t = b−R. In this note B counts bare edges in C, so 2B = Σ_C R. This agrees with the internal bare count on A only when C = A.

On A the union excess E and induced marked excess e satisfy E ≤ e. For an individual Q use 2|E(Q)|−8|V(Q)| on its own support. Put D = Σ_A(5−b), u = Σ_A(13−b−h). The marked cut is c = D−e−u. The system field named e totals **e+c** on A. The field ext totals **e+c+S+T**, where S and T are marked degree sums in I and M. In particular the inactive deficit from bare degree five and total slack are tI = Σ_I(5−b) and sI = Σ_I(13−b−h), so S = 8r+tI−sI. A centre with marked degree h, R internal bare contacts and slack s has exactly 13−h−R−s pure slots. The program uses its actual degree in every contact floor. At least max(0,a−u) active centres are saturated. At the last five cases every centre of A is saturated.

[Peeling.md](Peeling.md) proves the shared marked boundary, including joint restoration at a common heavy position. Apply it to I ∪ M. Its function floor(r+m,r,D−e) bounds c+S+T below. The smallest passing cut in Verify.cut is also necessary, by the Turán test. For a given m require X ≤ 4(H−m). This gives Slots.csv, including u at most D−e−cut_min. [Exterior.py](Exterior.py) exposes the individual inactive and mixed degree multisets and deficits lazily. Its `exterior(key,X,m)` uses the same variables as the options of [Fibre.cpp](../../integration/Fibre.cpp) without the objective-specific dominance. It is an outer enumeration. We need no assumption that the historic cheapest assignment is the only choice. The aggregate marked placements used there are detailed below.

[System.py](System.py) uses nonnegative vertex counts by (kind,b,h,R) and (b,p) and edge counts Y–C and Y–Y by these types. Equalities s, a and link exhaust exactly p positive neighbours of each pure type, t pure slots at each positive type and t pure neighbours at each pure type. The diagonal contributes twice. Balance checks the two counts of Y–C. Repeated neighbours are thus counted at the same positions in the restoration, path, width and degree rows. We allow fractional populations, independent permutations and edges without a simple-graph lifting check. All physical tables are included.

## Costs of restoring users

For a pure root y let F = N(y), an independent set of size b. For each C vertex outside F let B′,M′ count its bare and marked hits into F. Put

    δ = Σ(2−B′)₊,   τ = Σ(B′+M′−2)₊,
    S₀ = Σ B′,       J = Σ_{v∈F∩C} R(v),       M₀ = Σ M′.

The last sum equals Σ h(v) over F ∩ C. For S₀ add J and the p values in F ∩ Y. All these use the same incidence counts. Then

    S₀ + δ ≥ 2(n−p),       τ ≥ M₀−δ,       τ ≥ S₀+M₀−2(n−p).

Use [Families](../../pure_neighbourhoods/Families.md), [Coefficients](../../active_contacts/Coefficients.md) and [AnchorDemand](../../pure_neighbourhoods/AnchorDemand.md). For b = 10,11,12,13 the low-anchor limit is 17−b, so p ≤ 17−b+m. The raw total Σ_F(b_v−1) is at least 61,73,82,99+γ respectively. Use γ at max(0,p−m) from the nondecreasing table 0,0,1,3,3. The cap-two floors give δ ≤ 51,37,26,13 on all positive outsiders. At twelve with m = 0 use 25 on lows. On all roots use also 2(n−p), and n−p+zmax where zmax bounds the number with B′ = 0. The local raw filter credits at most eight doubled units per low anchor, fourteen per mixed and 24 per pure.

Call the zero-hit users zeros and the one-hit users singles, referring to bare hits only. Dropping k positions allows at most 13−b+k compatible insertions. Indeed take users whose bare anchors have been dropped, with no bare pair, no internal triangle and no pair forming a triangle at a retained position. Their union with the retained positions is safe. Counting conflicts through any old position only relaxes this rule. Singles with the same anchor are independent, so each group has at most 14−b users. At b = 10 through 13 use zero caps 17,8,3,0 as in [High](High.md). Thus δ is at most twice the zero cap plus (14−b)t+J, or twice the cap plus the sum of min(14−b, available singles) over anchors, using R or p as the availability. These and the preceding inequalities give min, pin, toC and the three clip rows. The cost column has mass 2τ in each class.

At twelve let z count zeros and k be a lower bound on the number of groups of size two. In System use only groups at pure anchors. If their singles number i, take k = (i−t)₊. Then δ ≤ 2z+t+k+J, since each extra single beyond the number of anchors requires a double. In [Refine.py](Refine.py) count also j′ singles at positive anchors, with k = (i−t)₊+(j′−p)₊. Here δ = 2z+i+j′. Each zero pair needs a conflict, each zero must conflict with each double and two doubles must conflict across the groups. Otherwise two, three or four users replace zero, one or two positions, respectively. The users in the last two replacements induce a bipartite graph. Consequently at least binom(z+k,2) conflicts must be paid from

    B − J + Σ_{v∈F∩C} L(v),

where L counts edges in the marked link. J distinct bare edges touch F and cannot be used. At eleven use exactly the zero, double and triple charges proved in [High](High.md), now on C. A conflict between a zero and a single uses a bare edge or a marked incidence of the single into F. One such incidence can serve at most two zeros at eleven, one at twelve, since the shared users are independent. Each zero needs at least one marked incidence by diameter. Hence the zero-to-group conflict cost in Refine is at most B+2(M₀−z) or B+M₀−z respectively, as in [Conflict](../../pure_neighbourhoods/Conflict.md). At fixed z the private table drops options only for a larger or equal deficit with smaller or equal positive single count, conflict demand and k.

### The three-zero charge

At twelve with z = 3 the zeros form a triangle. Each of its three pairs needs a witness in F ∩ C, necessarily different by K₄-freeness. For every double choose a conflict for each zero first. One member is chosen twice. Its edges to those zeros are marked because the zeros are adjacent. Thus both conflicts use witnesses in F, necessarily distinct. With its own bare anchor this gives at least one unit of τ per double.

Each zero has two neighbours in the triangle, two witnesses and a neighbour in each double, all distinct and in C. Thus t ≤ 9−k there. The three witnesses and the k repeated members are distinct vertices outside the triangle seeing two zeros each. In the marked link of a zero the other two zeros are adjacent. Their remaining neighbours are disjoint and miss at least one further position, since otherwise the two neighbourhoods give a bipartition. Therefore

    Σ_Z(h−3) ≥ 2(k+3),      Σ_Z h ≥ 2k+15.

Summing these charges for k at least each threshold uses at most |Y|−t occurrences per eligible vertex. This proves zero and zeroH with weights 1 and (h−6)₊. There are at most 24−2k bare incidences at the three zeros. Each positive anchor can witness at most h−3 conflicts with doubles from the zeros. With one zero in its link use the independent-neighbour bound h−3 of a nonbipartite triangle-free link. With two use the disjoint-neighbour argument above. This proves the z3 row by paying 3k conflicts.

## Path supply and a shared repair

Use the [doubled floor](../../integration/MiddleAudit.md) of [model.py](../../integration/model.py) at actual d = b+h, with eight guaranteed critical positions on A. Call this floor Fv. Sum over starts in C. As in [Contacts](../../active_contacts/Contacts.md), a bare final step pays two, a bare followed by a marked step pays zero and two marked steps pay one before closures and isolated paths are removed. An outsider pays at most four. A pure endpoint loses exactly 2τ by clipping from C starts. All triangles are in C. Subtracting three per marked incidence prepays six times the marked edge count. Thus the rank sum

    Σ_C [2R(b−1) + h(w−4) − Fv] + Σ_Y 2p(b−1) − 2Σ_Y τ

is at least six times the triangle surplus by the path identity. It is nonnegative by column independence. Where Q spans and its excess is at most 24 it is at least six by [Strict25](../../simultaneous_selection/transition/Strict25.md). Indeed outside-Q columns use only triangle rows outside Q and are independent there. For cap, bound all C-to-Y contributions by 4(n−p) per pure target, replacing the first two terms inside C by 2R(R−1)+2hR+h(h−4) and the Y term by 2p(p−1). No τ subtraction is required in cap.

At a positive middle v the lost marked orientations by closure and isolation are at least 2L(v), and at least 3h+[h odd] at active middles by the link lemma of Contacts. Elsewhere use min(3h,4h−10) by the same maximal triangle-free completion. A minimum-degree-two completion there has at least 2h−5 edges by the exclusive-group count, and minimum degree three suffices otherwise. This gives angle with the prepayment restored. In Refine take the maximum with 2L for angle and cap2. We use h ≤ L ≤ floor((h−1)²/4)+1, by a shortest odd cycle and Mantel on the remaining positions, with L ≥ 10 on A by the [small links](../../active_contacts/Coefficients.md). The lower bound h follows since no link component can be bipartite by signing. Linksum matches the total L over pure slots of each positive type with the L paid on the corresponding incidences. The endpoint and kink values on a type, and the two endpoints on its edge columns, span every intermediate value by linear interpolation. Rankcost totals 6ρ for the ambient triangle surplus ρ.

There is an additional **inc** row. For a saturated positive root v, start with its whole safe neighbourhood of size thirteen. Use exactly the repair assignments of MiddleAudit. The doubled contact deficit from four assigns two units to a unique bare hit, one to each end of a unique common edge, or one to the centre of a common three-position path. Positive deficit with no obstruction at all would itself extend to fourteen. At a position two assigned users cannot be nonadjacent, since both could replace that position. Hence at most two by K₄-freeness, and a bare repair is alone.

At a marked position allow one unit plus one if there is a bare repair. For two nonbare repairs the extra unit can be charged to isolated marked paths. The two users see the same position, so their mutual edge cannot be bare. They must form a triangle with another retained position, or the replacement works. This other position is nonadjacent to the removed position by K₄-freeness. In each common graph it is isolated, since every other nonisolated position would be adjacent to the repair position in the assigned edge or path. Both of these paths are marked at both steps. Charge half to each. A user receives at most two assignments, so every isolated path is charged at most once. Thus from the rank expression subtract h per saturated positive root. Reimburse at most h at each positive middle with R positive for bare repairs leading to C. A bare repair leading to y in Y at a marked position uses a zero of F with exactly one contact. Reimburse at most z there, zero for the triangle of three zeros, or the zero cap when unclassified. This proves inc ≥ 0. It leaves every deficient root with the original floor, without a saturation charge. Each of rank, angle and inc is a separate inequality.

## Deleting active vertices and pure neighbourhoods

By [Deletion](../../active_contacts/Deletion.md) and the [strict floor](../../integration/JointProof.md), at H = 34 every Q spans A in all groups with E ≤ 24 here. At E ≤ 22 any proper omission costs at least 16+8. The only E = 24 group has a = 33. One omission costs at least 18+8 by the order-32 strict bound and two or more cost at least 16+14. At H = 35 use the singleton comparisons only if a = 25 or E < 24. The remaining cases disable both phi and sh. At 34 the exceptional E = 30 rows also disable them. [High.md](High.md) treats E ≥ 44 independently.

After deleting any active in the spanning cases, the inherited marked graph has a good colouring. Keeping either colour with all bare edges gives a triangle-free graph with safe independent sets. Use g = phi(1) from [deletion_rows.py](../../active_contacts/deletion_rows.py). Sum the negated deletion inequality over all a choices. At w charge the initial (a−[active])g(w). Each marked hit costs g(w−1)−g(w), of which we count just eight per active target. Charge the exact pure bare hits from active neighbours. Each of the R directed bare steps from an active to C costs at least 76 by the table. This is the weakened phi row.

Let W = Σw and assume W ≤ U. Delete y and F for y pure. The remaining width is exactly W−2Σ_F w, since F is independent. No safe thirteen remains. If F meets A, two comparisons give

    W − 2Σ_F w ≥ 4 F12(66−b)

using the imported triangle-free edge table of deletion_rows. Otherwise delete one further active, losing at least sixteen width units since eight internal marked neighbours remain. Use 4 F12(65−b)+16. For p ≤ r+m the weaker option may be needed. Restore the difference times the fraction of the p positive positions that are active, rounding down per incidence, with zero restoration at p = 0. This gives sh. Strict uses the slack function G = (0,0,513,513,1400,2596) at h = 8,…,13. As in [Complete](../../simultaneous_selection/transition/Complete.md), for a spanning Q the total G is at most 1524(e+c)−760a−312 since increments are at most 1524. Use this only on the all-active low-excess refinement. Elsewhere −200000 is a vacuous lower bound for −ΣG.

### Simultaneous omissions

In Refine the possible marked exterior consists of at most one five. For a coloured restriction with M′ marked edges and T′ triangles, at least l = M′−T′ edges are never minority. The triangle-sharing conflict graph on these edges is triangle-free by [Omit](../../simultaneous_selection/transition/Omit.md), with at most T′ conflict edges. An independent subset can be omitted from the comparisons, increasing the required width by two per omitted edge.

For positive l take exactly l eligible edges. Here M′ ≤ 146 by the remaining (e,c) values. Independence is at least l/5. For l ≤ 45 use the bounds R(3,i) ≤ 1,3,6,9,14,18,23,28 for i = 1 through 8 in [Contact](../../pure_neighbourhoods/round3/Contact.md) and R(3,9) ≤ 37 by recursion. For 46 through 50, absence of an independent ten forces degree at least l−37 everywhere by considering nonneighbours, exceeding the edge budget 146−l. Above 50 the random-order bound gives at least l²/(292−l) by keeping each vertex earlier than all its neighbours and applying Cauchy.

When F hits A, l = Σ_F(L−h)−ρ with zero summands for pure positions. This follows by independence of F. If F misses A, the sum vanishes since the possible five has a five-cycle link. Hence the weaker sh bound suffices in that case. Sum fifteen times the sh remainders plus 6|Y|ρ minus six times all positive incidence values L−h to obtain omit ≥ 0. With an upper cap on ρ use five times the individual sh remainder plus twice that cap minus twice the incidence sum in gain. These are necessary comparisons, which can choose different colourings.

## Exact exclusion tree at 34

1. The [high prices](High.md) cover 72 records in four groups. Of the others, 100 nonempty (r,m,comparison flag) domains suffice, since X ≥ 83 implies m ≤ 13. [Proof.json.gz](Proof.json.gz) starts at W ≤ 1478 and B ≤ 135 by the degree caps. Each price lowers W or 2B, rounding W down to even. All domains fail except r = 0, m = 0 with W ≤ 1386, B ≤ 27 and r = 0, m = 1 with W ≤ 1378, B ≤ 25. The two exceptional flags in this replay are determined by the E test above, which agrees with j on the non-high 34 roster.
2. [Limit](Limit.py) excludes e+c ≥ 24 on both domains. At m = 0 one has c = 0. At m = 1 all marked neighbours of the mixed high are active, so c = 5,6,7. [Trim](Trim.py) joins all 210 possible (e,c,D) labels, including the labels already covered by Limit. It fixes e+c, D, u and the mixed marked sum. For a given X the width bound is 1206−D−u+8m−c+2X by the low sums, the mixed degree cap and b ≤ 9+(b−9)₊ on pure highs. Intersect every tested bound with the actual mask. This leaves nine triples and 140 triple/X choices. The sole mixed triple is (18,5,23).
3. [Refine](Refine.py) uses the full conflict and omission tests, fixing X. All mixed choices fail. The 31 remaining choices have e = 18 or 20. For [Last](Last.py) let K be the maximum k on a twelve with three zeros, pooling all maxima at most six, including absence, in K = 6. Thus K = 6,7,8,9 covers all cases. A maximum K ≥ 7 requires three positions with t ≤ 9−K and total h at least 2K+15. Sum positive parts above each threshold 7 through 11 on the eligible positions. At least one reaches ten. At e = 18 no thirteen is possible by G, so two reach ten for K ≥ 8. Even allowing a thirteen, the G cost then totals at least 1026, since one vertex carrying the entire excess above two nines must reach thirteen.
4. For a spanning Q use the [mixed slack budget](../../simultaneous_selection/transition/No14.md), [MaxNine31](../../simultaneous_selection/transition/MaxNine31.md) and [No13](../../simultaneous_selection/transition/No13.md). At e = 18 the entire marked graph equals Q and ΣG+312ρ ≤ 2352. At e = 20 either Q is the entire graph with bound 5400 or it lacks one edge. In the latter case both original endpoints cannot have degree twelve, since 2800 exceeds 2352. The increase in ΣG is thus at most 1196+887. The new edge has at most eight common neighbours since one new degree is at most twelve and its link has independence at most h−4 by the non-near-bipartite critical sublink. Indeed on the three complementary positions at most one edge gives a near cut and a two-edge path gives a bipartition. The triangle surplus rises by at most seven. Thus **6619** suffices in both cases. Last uses the weaker 7400 as well as ρ ≤ 17, since a single extra edge raises the old floor-divided cap of seven by at most seven. For X−D+e even the pure shortfall μ = Σ_Y(9−b)₊ is odd by the ambient degree sum. Reduce the width cap by two there.
5. Five cells of the 124 tests remain. They have (e,D,X,K) equal to (18,18,95,7), (18,18,95,8), or (20,20,X,8) at X = 93,95,97. All have u = 0 and μ even. [End](End.py) partitions every remaining integer B, using either μ = 0 (no pure below nine) or μ ≥ 2 (reduce the width cap by four). Diameter forces S₀+M₀ ≥ 33−p. Optionally separate spread Σ_C(h+R−9)₊ at eleven. For a pure eleven with z zeros, each zero has at least (z−4)₊ neighbours among zeros because its nonneighbours there are a clique. It also has a neighbour in F. Together with the c₀ guaranteed zero-to-group conflicts this gives z(z−4)₊+z+c₀ ≤ 9z+spread. Negative split in End.csv denotes spread ≤ 10, positive denotes ≥ 11. The 34 prices cover all branches. The largest integer upper bound for angle is **−8**, contradicting angle ≥ 0.

## At 35 and the residual obstruction

[Next.py](Next.py) replays the shared boundary and System columns, without crediting strict triangle surplus. Use r = 32−a, W ≤ 1486 and B ≤ 140. The comparison flag is 1 only for a = 25 or E < 24. For each m ≤ 15 use X ≤ 4(35−m). [Placement.py](Placement.py) checks the remaining aggregate tables at each X and c. AI, AM, II, IM and MM count marked edges between the indicated classes. They exhaust S = AI+2II+IM and T = AM+2MM+IM with c = AI+AM. Test both class boundaries separately by Peeling, the dense caps and the [mixed cut](../closure43/Peeling.md). For this projection a width lower bound is

    18a−2D+e+c + S+2 max(0,6r−S) + 12H+T+2X+6 ceil(X/4).

Every pure high contributing to X pays at least three additional bare units above six besides its excess. Reprice each inequality at the simultaneous values of e+c, ext, X, D, S, T and u. No fine variable is projected away before the tests it enters. A record bit is removed only when every covered option fails.

| a | r | Input records | Kept records | Kept states | Kept groups | Kept pairs |
|---:|---:|---:|---:|---:|---:|---:|
|25|7|37|0|0|0|0|
|26|6|238|4|3|1|6|
|27|5|258|9|5|2|17|
|28|4|224|14|7|2|27|
|29|3|156|6|3|1|11|
|30|2|184|165|48|5|909|
|31|1|271|257|69|7|1234|
|32|0|813|750|149|16|4395|
|All| |2181|1205|284|34|6599|

The input had 542 states, 59 groups and 11,723 pairs. Cheapest.csv minimizes (X,c,u,m,S,m5,m6,m7,AI,AM,II,IM,MM,D,e,j) lexicographically in each retained (H,a,E) group. These are aggregate passers of the explicit tests. The first missing condition is a common simple labelled graph realizing those contacts, with reciprocal marked links and the same repairs at every centre. For example at smallest a = 26 the first choice has six inactive vertices, S = 42, c = 18 and twelve internal marked edges. Turán equality would require the complete tripartite graph with parts 2,2,2. The external witnesses and active links for all six vertices still need simultaneous realization.

Intersecting with the [published contact masks](../../active_contacts/round5/README.md) at `72c35a3` and the order-26 theorem separately gives 252 states, 30 groups, 1,015 records and 5,539 pairs at H = 35. Adding the concurrent [greedy path cuts](../../simultaneous_selection/round5/Concurrent.md) at `f514a2ff7ab18fec4cc0890a576d5fc1e8fa1927` gives **196 states, 27 groups, 631 records and 3,430 pairs**. The least X is 81 at (35,32,46,46,46,2). In lexicographic key order the first survivor is (35,26,24,42,24,1) at X = 87. These intersections are reported separately from our intake.

## Verification details

Every system uses equalities followed by rows with total at least the stated right side. Price coefficients are integers, nonpositive on the latter rows. For each column compare its price with the scaled objective. If the greatest positive shortfall is d, add 13000d to the priced right side before floor division by 100000000. Indeed there are 67 vertex units, at most 435 edge units, at most 35 private options and at most 2·35·13² clipping units. This also bounds convexly split columns. Each target is integral on a physical graph. In Next the ceiling on the old numerator is (floor+1)·scale−1 before applying exact right-side changes. All reported outputs use the proved upper bounds only. No floating-point infeasibility report, timeout or conjectural graph property is a deletion certificate.
