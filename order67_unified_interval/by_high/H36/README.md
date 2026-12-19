# Reduced H = 36 is excluded

**Theorem, conditional on the historical projection and graph lemmas.** There is no completed reduced order-67 host with 36 highs in the noncolourable branch of [MiddleAudit](../../integration/MiddleAudit.md). The final contradiction is a negative upper bound on a count of bare edges. This is a computer-assisted proof outside Lean. It gives no independent exclusion of original H₀ = 36 or of the colourable branch.

## Reproduction and intake

From the repository root, on an LF checkout with assertions enabled, run

```sh
bash order67_unified_interval/by_high/H36/replay.sh
```

Use Python 3.11 or newer, GNU C++17, Bash and coreutils. Temporary files are built outside the tree. Optionally append an absolute directory containing `seeds` and `catalogue` from the order-26 search. The same hashes are checked in either mode. `Replay.py --write` regenerates the six derived CSVs only, assuming the component lemmas. The shell driver also checks the exceptional row, exterior enumeration and witness calculations. No LP solver is needed to verify the certificates.

The initial Git fetch returned `5e293561975f2316af44f4aab2c2822dc96a08ac`. The separate comparison checkout at `1a9cb153674c52b2dcffd1f548fa3be8e15a7915` contains its history plus 29 commits. Both `Impact.py` and `Frontier.py` passed in `critical_transfer/round17`. The subsequent fetch through `180f9a38e639dec7c147377ddc9df2cf7da60ec3` added H35, H37, H38, H39 and H40 directories only. No H36 mask changed. The order-28 floor agrees with H37 and H38. We obtain 128 at order 29 here. No other endpoint exclusion enters this proof.

[Inputs.py](Inputs.py) pins the exact header and H=36 lines of Round 17 `After.csv.gz` (full file SHA-256 `306697cf17ff448cacfc17aded7ed00839643169dd35890c640f5e6d0bcdb0d6`) and the eight 125-edge rows of `Populations.csv`. The extracts are supplied because the fetched branch lacked those later rounds. If the full files are present they are checked as well. Set `H36_R17` to the absolute Round 17 directory to require both comparisons. References to Rounds 6–17 in the notes refer to that comparison checkout.

| Last check applied | States | Groups | Records | Record/X pairs |
|---|---:|---:|---:|---:|
| Round 17 | 423 | 45 | 1,687 | 9,422 |
| A27 | 422 | 44 | 1,686 | 9,421 |
| Exterior | 401 | 41 | 1,570 | 8,717 |
| Shared | 68 | 13 | 177 | 997 |
| Roots | 43 | 8 | 90 | 425 |
| Witness | 24 | 5 | 42 | 115 |
| Long | 4 | 2 | 5 | 36 |
| Single | 1 | 1 | 1 | 4 |
| Doubles | 0 | 0 | 0 | 0 |

[Removed.csv](Removed.csv) partitions the input by key (H,a,E,D,e,j) and decimal removed mask. A bit at X refers to exactly that pure excess. Each ID names the first complete exclusion of that bit across all exterior choices. The replay recomputes the extrema and `near` (bits 67–80 shifted right by 67) and checks a second, expanded set partition. States use (H,a,E,D), groups (H,a,E). [After.csv](After.csv) has the original header. [Groups.csv](Groups.csv) lists surviving (H,a,U,I,j) with possible individual orders and orders immediately before the last deletion. Both have no data rows. There are no timed-out branches.

## Supports and witness bounds

Use a K₄-free host of order 67, maximum degree 13, no safe fourteen, diameter at most two and no nonempty partial signing splitting every touched triangle. The last two properties come from completion and reduction. A safe set avoids bare edges and triangles. Keep all markings inherited. The union R of edge-minimal noncolourable marked witnesses has support A of size a. Each individual witness Q is contained in the 31 lows by minimum degree eight. Its M edges, the union's U = 4a+E/2 and the number I = 4a+e/2 of marked edges induced by A must be distinguished.

| Order n | M at least | F = 2M−8n at least | Justification |
|---|---:|---:|---|
| 27 | 125 | 34 | Imported Rounds 13–15, including minimum order 27 |
| 28 | 125 | 26 | [Closed stars](Star.md) with 39 exterior vertices |
| 29 | 128 | 24 | [Closed stars](Star.md) with 38 exterior vertices |
| 30 | 131 | 22 | [Prescribed paths](Small.md) |
| 31 | 136 | 24 | [Prescribed paths](Small.md), [eleven-set loss](Drop11.md), [nine-links](Nine.md) |

The imported order and edge bounds apply to an embedded minimal witness in this reduced interval. The exterior of a witness at order 27, 28 or 29 has at most four lows here, so it admits a good inherited colouring. The 65-edge prescription theorem and exceptional small-order checks used in the component notes are imported at their stated scopes. The order-31 path and nine-link calculation uses only the individual critical graph, K₄-freeness, maximum degree 13 and the cited local results.

A witness on n = a−s vertices costs at least M+8s−⌊s²/3⌋ union edges by minimum union degree and Turán on the omitted vertices. Equivalently require F+8s−2⌊s²/3⌋ ≤ E. The first two price layers safely use the older floors (34,18,20,20,20) from the comparison and [Concurrent](../../simultaneous_selection/round5/Concurrent.md). Write h₀ for one plus the greatest possible s under those floors. Every h₀-subset of A meets every witness. A surviving witness before the final greedy deletion misses all earlier j−1 vertices, even if its support loses more vertices. The Witness stage uses the new table and requires an order satisfying both conditions.

* At a=27 the only row is (36,27,34,46,34,1), X=88. Every witness equals the 125-edge union and induced marked graph. [Exception](Exception.md) recomputes 40-position coverage for each population with c+u=12. Each admits 16 preliminary (B,u) pairs there. The four inactive lows force at least five mixed highs, giving score at most 38,072 versus at least 38,096.
* At a=28 an omitted active would cost at least 133 union edges against U≤129. Thus every witness spans. The Shared stage already removes all rows at a=28,29 after the boundary check. The individual star floors are separately verified.
* At a=30 the last possibilities have E=20 and fail Witness. At a=31 the longer runs fall to Witness or Long. The five remaining single-deletion records have (E,D,e) equal to (24,24,24), (24,25,24), (24,26,24), (24,26,26) or (26,26,26). Every witness spans, and all highs are pure.

## One host throughout the deletion tests

Follow [Proof](../../integration/Proof.md) and [JointProof](../../integration/JointProof.md). Put C equal to A together with r=31−a inactive lows and m mixed highs. Put Y equal to the 36−m pure highs. Only C carries marked edges. For v in C use bare and marked degrees b,h, internal bare count Rᵥ and t=b−Rᵥ pure neighbours. For y in Y use degree b and p neighbours in C. Define w=2b+h, W=Σw, W_C=Σ_C w and B=Σ_C Rᵥ/2. The code uses I and M as *class tags* for inactive lows and mixed highs. On the original support let D=Σ_A(5−b), with active degree slack u and marked cut c. Then c+u=D−e, W_A=18a−2D+e+c. The price parameter named e is e+c. X is Σ_Y(b−9)₊.

[Boundary](Boundary.md) derives the marked sums S,T on the two exterior classes and a lower bound L on the sum of the successive maximum active weights on the actual run. Intersect the exterior choices with [Placement](../../inactive_recurrence/round5/Placement.py), applying its class cut and internal edge bounds and the mixed cut 5m₅+4m₆+3m₇ on the same partition. For each fixed choice,

    W_C ≤ W_A + min(10r+S,26r−S) + 26m−T,
    W ≤ that bound + 18|Y| + 2X − 2π.

Here π is the parity of 13a−u + min(S+5r,13r) + 13m + 9|Y| + X. That upper completion of the ordinary degree sum must lose one or more units when odd, each lost unit reducing w by two at fixed marked counts. The minimum X of 82 gives m≤15, so 2B≤155+8m≤275. The initial B cap 140 suffices. [Audit](Audit.py) enumerates the exterior in reverse order and checks 426,269 choices with an independent marginal-cost implementation of the terminal comparison. Of these, 109,105 continue to the incidence table.

### Incidence and link charges

Use [System.py and its proof](../../inactive_recurrence/round5/README.md) with H=36. Retain its vertex masses, slot and edge balances, rank, angle, cap, private group, raw contact, clipping and three-zero rows. All depend only on the stated host properties, n=|C|, |Y|, the numbers of mixed and inactive vertices, and true degree types. The conditions for peeling hold since r≤4, r+m≤19 and only the inactive lows can have exterior marked degree over seven. Drop the historical strict row. Use the averaged singleton row phi only when h₀=1. The restoration and contact proofs of the upstream inc and needM rows apply also with inactive lows, which have bare degree at most five. For a pure root of degree b≥10 at most 17−b of the p positions are lows. A zero, meaning a C outsider without a bare contact into its neighbourhood, needs a marked hit by diameter. There are none when p=0.

Here [Incidence.py](Incidence.py) adds a per-type check of the doubled contact floor. At a C root each pure neighbour of degree d contributes 2(d−1). Bare middles in C contribute at most 8Rᵥ+6 min(m,Rᵥ). Marked middles contribute at most 17h+3 min(m,h−k) where k=8 on A and zero elsewhere. This follows from the respective width caps 18,21 and k guaranteed low neighbours. Subtract twice the number l of edges of the marked link for triangle closures. Use l≥h and l≥10 on A, as justified in the upstream contact proof. A separate inc row pays the saturated-root repair charge of that proof. These tests spend no loss twice in the same row.

### Summing closed-neighbourhood tests by class

In either comparison after a terminal deletion, take the bare edges and one colour of the surviving marked edges. It is triangle-free, and independent sets are safe. Thus its independence number is at most 13. Deleting a closed neighbourhood leaves independence number at most 12. In a residual of order n with k positions of C, e′ edges and degree sum D′ on these positions, [Terminal.py](Terminal.py) bounds

    s e′ + β D′ ≥ T(n,k,β),      s=1000, β≥0.

Use at least s times the imported T₁₂(n) floor. For n≥52 use also the [second deletion](../../simultaneous_selection/round5/Residual.md). For a degree i between zero and twelve set f(i)=2(i²+T₁₁(n−1−i))−ni. Omit impossible residual orders above 58. Summing the closed-neighbourhood bounds gives Σ f(i)≤0. For each selected positive slope v put

    c = min_i (s f(i) + (s+2β)v i),    d = min_i (s f(i) + sv i).

Then k c+(n−k)d ≤ 2v(s e′+β D′). Take the floor after dividing and maximise the lower bounds. The two edge tables are the historical overlap inputs. No sharpness of the tangents is assumed.

In one terminal comparison of order N let d be a vertex degree, P its number of C neighbours, and J its C indicator. At a root x delete its closed neighbourhood. The residual has N−1−dₓ vertices, k−Jₓ−Pₓ in C when k were in C before deletion. The lost edge count is the sum of neighbour degrees. The lost C-degree sum equals Σ over neighbours of (P+Jd). Indeed the neighbourhood is independent, and the contributions back to a C root count its own lost degree. Sum the tangent over roots in a class Z=C or Y of size z. Writing q for the number of neighbours in Z yields the following total at most zero, summed over all vertices,

    s(2qd−zd) + 2β(q(P+Jd)−zJd)
        + 2[vertex in Z] T(N−1−d,k−J−P,β).

Add both comparisons and minimise each row over the split of each surviving marked degree between the colours. The same deletion choices and losses occur in every row. Allowing different minimisers weakens the necessary inequalities.

For the actual j deletions, N=67−j and k=31+m−j. Each initial type is partitioned between deleted actives and survivors by numbers of lost internal bare and marked neighbours, at most j combined. Pure losses equal exactly the deleted pure slots. The deleted sums of Rᵥ and h less the respective surviving losses are twice the corresponding internal edge counts on the deleted set. They are nonnegative with sum at most 2⌊j²/3⌋. Each chosen vertex has at least eight later marked neighbours in the current active support. Counting later deleted neighbours once gives at least 8j−⌊j²/3⌋ marked hits on surviving initial actives. The original weights of the deleted vertices total at least L, and the total weight loss including survivors is at least 2L. This encodes a common hitting vertex at j=1, without assuming arbitrary singleton deletions work. At longer runs no witness-specific choice of deletion sequence is allowed.

### Comparisons centred at a pure vertex

For y pure, F=N(y) is independent. Delete y and F. Every independent set in a subsequent comparison can include y again. We can therefore use the same T with independence bound 12 as soon as all witnesses are hit. The exact remaining width and C-width before any additional deletion are

    W′ = W − 2Σ_F w,
    D′ = W_C − 2Σ_{F∩C}(b+h+Rᵥ) − 2Σ_{F∩Y}p.

All hits are counted on the same incidence table. Write f=|F∩A|. If f≥h₀ no witness survives. Otherwise the following bounds justify the extra deletion charges in [Roots.py](Roots.py).

In a nonempty live union of order t and excess g, the [designation argument](../../active_contacts/Partners.md) gives at least 8t−4g designations. A vertex designating x cannot occur in any witness missing x. If every vertex can be omitted and every omission has size at most d, there are at most t(d−1) designations. At t≤30 and g≤44 no witness can omit three vertices, since at t=30 that already costs 34+18. We have 8t−176>t for t≥27. At t=31 and g≤42, four omissions cost at least 34+22 and 8t−168>2t. Hence each of these unions has a common vertex. One common vertex has degree at least nine. Otherwise propagate common membership from a common eight to its eight neighbours and through a connected minimal witness. This would give an eight-regular witness of positive excess.

After any active is lost the live order is at most 30 and its excess is at most 52−8 by the support drop. In general, E≤42 suffices for one additional deletion even if F misses A. This includes every actual input with h₀≤2. At E>42 with no active lost, first choose a maximum union degree, at least ten. If necessary follow it by the preceding common deletion. Thus i=0,1,2 additional deletions cost at least cᵢ=0,9,19 in successive weight, and remove at least 16i in C-width by their live marked incidences. With n=31+m we get

    sW′+2βD′ ≥ 4 T(66−b−i,n−p−i,β) + 2s cᵢ + 32βi.

Minimise the right side over permitted counts, using i=0 if p≥r+m+h₀, at most one if p>r+m or h₀≤2, and otherwise up to two. Let the resulting bound be L₀ and the direct i=0 bound be L₁. Add

    ⌊(L₁−L₀)/max(1,p−h₀+1)⌋ (f−h₀+1)

to L₀. This is nonpositive when f<h₀ and otherwise affordable by direct deletion. The all rows sum over y, and sh uses β=0 at a fixed pure type with a W upper bound and outward rounding.

[Tight.py](Tight.py) also uses the per-type rows at positive β with a W_C upper bound. When h₀=1 and p=0, any active can be removed. The average cost is (W_A−2Σ_F p)/a. Here W_A≥18a−2(a−1)+20 by the checked D and e+c limits. Round this constant down and each credit up separately. For the diameter row order the p positive anchors in F. Each positive outsider missing all b−p pure anchors must see a positive one. Assign it to the last such anchor i. That class is safe as a subset of its anchor's neighbourhood and misses all pure and later anchors. Its size is at most 13−(b−p)−(p−i). Hence at most ⌊p(27−2b+p)/2⌋ outsiders miss the pure anchors. This bounds the zeros as well. The other outsiders cost at least one hit each from pure anchors.

### Long, Single and Doubles

[Detailed.py](Detailed.py) is used only at a=31 with at most one mixed high. It applies the [private group and link refinements](../../inactive_recurrence/round5/README.md) for degree eleven and twelve on C. The upstream enumeration allows two extra outsiders here, a relaxation. The degree-twelve triangle of three zeros needs three distinct positive witnesses. The private options replace a count only by an option with the same zero count, no greater conflict demand, positive-anchor single count or double bound, and at least the same deficit allowance. Keep the link size l consistent over all pure slots of a given type. Endpoints and the kink of the angle loss max(3h+[h odd],2l) on A suffice by interpolation. At the possible mixed high h≤7 use max(4h−10,2l). The weighted sums of l across the slots agree exactly. The Long prices use this refinement on the four remaining (m,j) domains.

For Single, m=0, e≤26 and every singleton hits. The [rank test](../../active_contacts/Rank.md) gives triangle surplus ρ≥1 as 7E<6·31, and the surplus transfers to the induced graph by column independence. Thus both rank and Σ(2l−3h) are at least six. [All.py](All.py) sums the classwise comparisons over all 31 deletions. For an active, respectively Rᵥ, h and 30−Rᵥ−h deletions cost one bare neighbour, one marked neighbour or neither. For a pure vertex p deletions lose one neighbour. The graph data are shared across the 31 comparisons.

Use also the [omission argument](../../simultaneous_selection/transition/Omit.md) with the one-fifth estimate proved in the [restoration ledger](../../inactive_recurrence/round5/README.md). For a pure neighbourhood meeting A, the residual has at most 137 marked edges. Its edges minus triangles equal Σ over F∩A of (l−h), less ρ. At least one fifth of the positive part of this difference may be omitted while retaining both safe comparisons. Each omitted edge raises the required width by two. When F misses A the expression is nonpositive. Thus five times the aggregate β=0 slack, plus 2s·36ρ minus 2sΣ_A t(l−h), is nonnegative. This is the omit row.

The sole remaining key has a=31, D=e=E=24, j=1 with X in {95,97,98,99} and B≤9. Every Q spans and has at least 136 edges, exactly the induced marked edge count. Thus Q is the whole marked graph, all lows are saturated, and W_C=534. From the complete eight- and nine-seed file checked in `star.sh`, link sizes at these degrees are at most 12 and 16, with at least two and one heavy neighbours respectively. Each such neighbour reduces the local 17h supply by at least one. At degrees 10 through 13 use the [critical link ceilings](../../simultaneous_selection/transition/No13.md) 20,26,31,37. Impose the link bounds in aggregate at each vertex type and each incidence type, preserving interpolation.

At a degree-twelve pure root with three zeros write k for the lower bound on the number of double groups in its private option. By the [three-zero charge](../../inactive_recurrence/round5/README.md) each zero has t≤9−k, and the three marked degrees sum to at least 2k+15. Take K to be the maximum of six and these k, using six also in their absence. Thus K∈{6,7,8,9}. For K≥7 there are at least three positions with t≤9−K and, on those positions together, Σ(h−i)₊≥2K+15−3i for each i=7,…,12. [Final.py](Final.py) tests the four alternatives at every surviving X. All sixteen prices give B<0. The largest implied integer upper bound is **−2**, at X=99 and K=8.

## Integer verification

The two compressed JSON files store the prices, with layers 0 and 1 for Shared and Roots, layer 2 for Long and 3-e-D for Single. [Prices.csv](Prices.csv) gives the domain, zero-based index, caps on W, B and optionally W_C, objective switch and before/after **placement** counts. A placement fixes one key, X, m,c,S,T. Grouping or projection never permits switching between placements halfway through a chain. [Final.csv](Final.csv) gives each final price's X,K, width cap, incoming B cap, tested B cap, integer margin and resulting integer bound.

All columns have nonnegative mass. Use unrestricted prices on equalities and nonnegative prices on lower bounds. For a price vector λ the verifier evaluates every column d and takes the greatest positive excess of λ·d over q d_B in each family, zero if none, where q=10¹⁶ for a B price and zero otherwise. Upper bounds on total mass are 62,8,30,72 on the doubled active, inactive, mixed and pure vertices including their terminal copies, 435 on each edge family, 36 on private choices and 2·36·13² on clipping. Splitting by convex interpolation preserves mass. Subtract the sum of these error allowances from λ times the exact right side. The resulting margin is at most −2qB because d_B totals −2B. A positive margin excludes. For q>0 also tighten the integer B cap by floor division. Subsequent caps are verified before use.

[Crosscheck.py](Crosscheck.py) evaluates the same certificates independently by transposing the coefficient arrays. The numerical discovery solver plays no part in verification. The upstream Lean results described in [JointProof](../../integration/JointProof.md) cover selected arithmetic and reduction interfaces. Neither these new graph deductions, the imported later witness floors nor the complete mask exclusion are formalised in Lean.
