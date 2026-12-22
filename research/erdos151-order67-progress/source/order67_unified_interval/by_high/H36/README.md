# Reduced H = 36 is excluded

**Theorem, conditional on the historical projection and graph lemmas.** There is no completed reduced order-67 host with 36 highs in the noncolourable branch of [MiddleAudit](../../integration/MiddleAudit.md). The final contradiction is a negative upper bound on a count of bare edges. This is a computer-assisted proof outside Lean. It gives no independent exclusion of original H₀ = 36 or of the colourable branch.

## Repair and endpoint

**Together with the [reduced lower bound of 36](../H34/README.md), this gives $H\ge37$.** Signing and completion can increase $H$. This statement concerns the reduced count only.

The earlier proof at `c53a340ca6216b5cb7eb74434019b77f83303cca` allowed only one bare continuation for each marked step through a positive middle. A collision and a reverse repair can use distinct continuations. See the [bare-spoke example](../H34/README.md). Of 184 historical prices, 135 used the affected row. Even replacing the allowance by $h\min(2,R)$ and granting $B\le9$, the eight final prices with $X\in\{95,97,98,99\}$ and $K\in\{8,9\}$ lost their contradictions.

The present proof **removes the entire repair row** from all models. [Domains.py](Domains.py) rejects any certificate basis containing `inc` or `inc2`. All 67 prices are new. The final branch starts at $B\le65$ from the degrees alone and checks all 80 combinations in the input. There is also a [direct link-count proof](Eight.md) for the eight previously failed cases. No old price or intermediate bound is imported.

## Reproduction and intake

From the repository root, on an LF checkout with assertions enabled, run

```sh
bash order67_unified_interval/by_high/H36/replay.sh
```

Use Python 3.11 or newer, GNU C++17, Bash and coreutils. Temporary files are built outside the tree. Optionally append an absolute directory containing `seeds` and `catalogue` from the order-26 search. The same hashes are checked in either mode. `Replay.py --write` regenerates the six derived CSVs only, assuming the component lemmas. The shell driver also checks the exceptional row, exterior enumeration and witness calculations. No LP solver is needed to verify the certificates.

[Discover.py](Discover.py) is optional numerical discovery with NumPy and SciPy. Run `python3 -B order67_unified_interval/by_high/H36/Discover.py OUTDIR` with a new output directory outside the checkout. It prices the convex hull of the right sides of each group, then checks the rounded integer vector against every original placement. Output depends on the solver. Only the integer replay certifies a proposed file.

The repair started at research commit `4bfeeca051a18d461cc7260de663c5d4e6df7133`. The subsequent fetch through `da214219b3d51037423cfbcb79b4fd7321ff385c` brought H38 and H39 changes only. The separate Round 17 comparison has revision `1a9cb153674c52b2dcffd1f548fa3be8e15a7915`. Its Impact.py and Frontier.py were replayed. Neither another high-count exclusion nor a result from H37 is needed to exclude H36.

[Inputs.py](Inputs.py) pins the exact header and H=36 lines of Round 17 `After.csv.gz` (full file SHA-256 `306697cf17ff448cacfc17aded7ed00839643169dd35890c640f5e6d0bcdb0d6`) and the eight 125-edge rows of `Populations.csv`. The extracts are supplied because the fetched branch lacked those later rounds. If the full files are present they are checked as well. Set `H36_R17` to the absolute Round 17 directory to require both comparisons. References to Rounds 6–17 in the notes refer to that comparison checkout.

| Last check applied | States | Groups | Records | Record/X pairs |
|---|---:|---:|---:|---:|
| Round 17 | 423 | 45 | 1,687 | 9,422 |
| A27 | 422 | 44 | 1,686 | 9,421 |
| Exterior | 401 | 41 | 1,570 | 8,717 |
| Witness | 244 | 31 | 851 | 4,383 |
| Shared | 122 | 21 | 445 | 2,267 |
| Roots | 92 | 15 | 384 | 2,078 |
| Long | 12 | 2 | 17 | 282 |
| Single | 1 | 1 | 1 | 20 |
| Doubles | 0 | 0 | 0 | 0 |

[Lower.py](Lower.py) joins the exact [Round 5 masks](../../integration/round5/update/Reduced.csv.gz) to this roster. All 1,687 Round 17 records have unchanged masks there. Of the original 2,270 records and 12,554 pairs, the other 583 records and 3,132 pairs fail the witness-order and greedy-length test below. The join checks this in ordinary edge counts independently of the excess-based implementation. For the complete lower endpoint from the reconciled Round 5 inputs, first run `bash order67_unified_interval/by_high/H34/replay.sh` (also checks H35) and then the H36 command. The earlier graph and catalogue theorems remain prerequisites.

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

A witness on n = a−s vertices costs at least M+8s−⌊s²/3⌋ union edges by minimum union degree and Turán on the omitted vertices. Equivalently require F+8s−2⌊s²/3⌋ ≤ E. Apply the entire table **before** any price. Write h₀ for one plus the greatest possible s. Every h₀-subset of A meets every witness. A surviving witness immediately before the last greedy deletion misses all earlier j−1 vertices, even if the support loses more vertices along the way. Thus there must be an allowed s ≥ j−1. We do not assume all witnesses survive the same deletions. The new placement partition uses h₀ from the full table throughout.

* At a=27 the only row is (36,27,34,46,34,1), X=88. Every witness equals the 125-edge union and induced marked graph. [Exception](Exception.md) recomputes 40-position coverage for each population with c+u=12. Each admits 16 preliminary (B,u) pairs there. The four inactive lows force at least five mixed highs, giving score at most 38,072 versus at least 38,096.
* At a=28 an omitted active would cost at least 133 union edges against U≤129. Every witness there spans. All remaining placements at a=28,29 fail Shared.
* At a=30,31 the availability of the stronger witness floors before pricing changes both h₀ and the groups needing detailed comparison. The exact partition is given below.

## One host throughout the deletion tests

Follow [Proof](../../integration/Proof.md) and [JointProof](../../integration/JointProof.md). Put C equal to A together with r=31−a inactive lows and m mixed highs. Put Y equal to the 36−m pure highs. Only C carries marked edges. For v in C use bare and marked degrees b,h, internal bare count Rᵥ and t=b−Rᵥ pure neighbours. For y in Y use degree b and p neighbours in C. Define w=2b+h, W=Σw, W_C=Σ_C w and B=Σ_C Rᵥ/2. The code uses I and M as *class tags* for inactive lows and mixed highs. On the original support let D=Σ_A(5−b), with active degree slack u and marked cut c. Then c+u=D−e, W_A=18a−2D+e+c. The price parameter named e is e+c. X is Σ_Y(b−9)₊.

[Boundary](Boundary.md) derives the marked sums S,T on the two exterior classes and a lower bound L on the sum of the successive maximum active weights on the actual run. Intersect the exterior choices with [Placement](../../inactive_recurrence/round5/Placement.py), applying its class cut and internal edge bounds and the mixed cut 5m₅+4m₆+3m₇ on the same partition. For each fixed choice,

    W_C ≤ W_A + min(10r+S,26r−S) + 26m−T,
    W ≤ that bound + 18|Y| + 2X − 2π.

Here π is the parity of 13a−u + min(S+5r,13r) + 13m + 9|Y| + X. That upper completion of the ordinary degree sum must lose one or more units when odd, each lost unit reducing w by two at fixed marked counts. The minimum X of 82 gives m≤15, so 2B≤155+8m≤275. The initial B cap 140 suffices. [Audit](Audit.py) enumerates the exterior in reverse order and checks 426,269 choices with an independent marginal-cost implementation of the terminal comparison. Of these, 109,105 continue to the incidence table.

### Incidence and link charges

Use [System.py and its proof](../../inactive_recurrence/round5/README.md) with H=36. Retain its vertex masses, slot and edge balances, rank, angle, cap, private group, raw contact, clipping and three-zero rows. All depend only on the stated host properties, n=|C|, |Y|, the numbers of mixed and inactive vertices, and true degree types. The conditions for peeling hold since r≤4, r+m≤19 and only the inactive lows can have exterior marked degree over seven. Drop the historical strict row. Use the averaged singleton row phi only when h₀=1. The low-anchor bound used in needM applies also with inactive lows, which have bare degree at most five. For a pure root of degree b≥10 at most 17−b of the p positions are lows. A zero, meaning a C outsider without a bare contact into its neighbourhood, needs a marked hit by diameter. There are none when p=0.

Here [Incidence.py](Incidence.py) adds a per-type check of the doubled contact floor. At a C root each pure neighbour of degree d contributes 2(d−1). Bare middles in C contribute at most 8Rᵥ+6 min(m,Rᵥ). Marked middles contribute at most 17h+3 min(m,h−k) where k=8 on A and zero elsewhere. This follows from the respective width caps 18,21 and k guaranteed low neighbours. Subtract twice the number l of edges of the marked link for triangle closures. Use l≥h and l≥10 on A, as justified in the upstream contact proof. The local inequality uses only the doubled contact floor and triangle closures. There is no reimbursement row.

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

### Disjoint placement classes

Of 109,105 exterior choices, 17,252 survive Witness. [Prices.py](Prices.py) groups by (a,m,j,h₀) with the following split. Each placement uses just one class, including all its right sides from the same host.

* Use `base` except when a≥30, m=0, j=h₀=1 and D<a. In that exception use `small`, except that when a=31 and e≤26, separate D=24, 25, 26 and 27–30. Here the cut vanishes, so e+c=e. The D=24 branch is checked by Doubles. The other three are Single.
* For `base` use Shared at a<30 or h₀=1. For remaining `base` and `small` use Roots if a=30 or m>1, and Long otherwise. The names describe the model used, so Long can include a singleton deletion. Every use of Tight with h₀=1 checks D<a and e+c≥20.
* Shared uses the basic incidence and terminal rows. Roots adds Tight. Long adds Detailed, and Single uses all these plus All. Each class starts at B≤140. In Single the D=25 chain reduces this to 10 and then 6 before exclusion, and D=26 reduces it to 9. All other nonfinal classes close with one price each.

| Model | Groups | Placements | Prices |
|---|---:|---:|---:|
| Shared | 25 | 13,713 | 25 |
| Roots | 9 | 768 | 9 |
| Long | 13 | 2,489 | 13 |
| Single | 3 | 262 | 6 |
| Doubles | 5 intervals after splitting K | 20 before splitting K | 14 |

### Long, Single and Doubles

[Detailed.py](Detailed.py) is used only at a=31 with at most one mixed high. It applies the [private group and link refinements](../../inactive_recurrence/round5/README.md) for degree eleven and twelve on C. The upstream enumeration allows two extra outsiders here, a relaxation. The degree-twelve triangle of three zeros needs three distinct positive witnesses. The private options replace a count only by an option with the same zero count, no greater conflict demand, positive-anchor single count or double bound, and at least the same deficit allowance. Keep the link size l consistent over all pure slots of a given type. Endpoints and the kink of the angle loss max(3h+[h odd],2l) on A suffice by interpolation. At the possible mixed high h≤7 use max(4h−10,2l). The weighted sums of l across the slots agree exactly. All uses of this refinement have a=31 and m≤1.

For Single, m=0, e≤26 and every singleton hits. The [rank test](../../active_contacts/Rank.md) gives triangle surplus ρ≥1 as 7E<6·31, and the surplus transfers to the induced graph by column independence. Thus both rank and Σ(2l−3h) are at least six. [All.py](All.py) sums the classwise comparisons over all 31 deletions. For an active, respectively Rᵥ, h and 30−Rᵥ−h deletions cost one bare neighbour, one marked neighbour or neither. For a pure vertex p deletions lose one neighbour. The graph data are shared across the 31 comparisons.

Use also the [omission argument](../../simultaneous_selection/transition/Omit.md) with the one-fifth estimate proved in the [restoration ledger](../../inactive_recurrence/round5/README.md). For a pure neighbourhood meeting A, the residual has at most 137 marked edges. Its edges minus triangles equal Σ over F∩A of (l−h), less ρ. At least one fifth of the positive part of this difference may be omitted while retaining both safe comparisons. Each omitted edge raises the required width by two. When F misses A the expression is nonpositive. Thus five times the aggregate β=0 slack, plus 2s·36ρ minus 2sΣ_A t(l−h), is nonnegative. This is the omit row.

The sole remaining key has a=31, D=e=E=24, j=1. Every X from 85 to 104 has exactly the unmixed placement. Thus 2B≤Σ_A b=5·31−24=131 and B≤65, independently of all earlier prices. Every Q spans and has at least 136 edges, exactly the induced marked edge count. Thus Q is the whole marked graph, all lows are saturated, and W_C=534. From the complete eight- and nine-seed file checked in `star.sh`, link sizes at these degrees are at most 12 and 16, with at least two and one heavy neighbours respectively. Each such neighbour reduces the local 17h supply by at least one. At degrees 10 through 13 use the [critical link ceilings](../../simultaneous_selection/transition/No13.md) 20,26,31,37. Impose the link bounds in aggregate at each vertex type and each incidence type, preserving interpolation.

At a degree-twelve pure root with three zeros write k for the lower bound on the number of double groups in its private option. By the [three-zero charge](../../inactive_recurrence/round5/README.md) each zero has t≤9−k, and the three marked degrees sum to at least 2k+15. Take K to be the maximum of six and these k, using six also in their absence. Thus K∈{6,7,8,9}. For K≥7 there are at least three positions with t≤9−K and, on those positions together, Σ(h−i)₊≥2K+15−3i for each i=7,…,12. [Final.py](Final.py) tests the four alternatives at every surviving X. The [fourteen final prices](Closure.json.gz) give these limits. The magnitudes of negative bounds depend on the normalization.

| K | X | W cap | Successive B caps |
|---:|---|---:|---|
| 6 | 85–104 | 1388 | 65, 11, −5000 |
| 7 | 85–99 | 1380 | 65, 11, 8, −5000 |
| 7 | 100–104 | 1388 | 65, 11, −5000 |
| 8 | 85–104 | 1388 | 65, 11, 7, 5, 2, −5000 |
| 9 | 85–104 | 1388 | 65, 9, −5000 |

## Integer verification

[Separation.json.gz](Separation.json.gz) stores each nonfinal group key, layer number (0 through 3 in table order) and chain of (W cap, B cap, W_C cap, price). [Closure.json.gz](Closure.json.gz) stores K, the inclusive X endpoints and the chain of (W cap, B cap, price). [Prices.csv](Prices.csv) and [Final.csv](Final.csv) give the smallest margin across the corresponding placements at each step. A placement fixes one key, X, m,c,S,T. For each step take the maximum width caps over the actual group, retaining the exact individual right sides. No price relies on a single favourable placement. [Replay.py](Replay.py) projects a record/X bit out only once every compatible placement is excluded.

All columns have nonnegative mass. Use unrestricted prices on equalities and nonnegative prices on lower bounds. For a price vector λ the verifier evaluates every column d and takes the greatest positive excess of λ·d over q d_B in each family, zero if none, where q=10¹⁶ throughout. Upper bounds on total mass are 62,8,30,72 on the doubled active, inactive, mixed and pure vertices including their terminal copies, 435 on each edge family, 36 on private choices and 2·36·13² on clipping. Splitting by convex interpolation preserves mass. Subtract the sum of these error allowances from λ times the exact right side. The resulting margin is at most −2qB because d_B totals −2B. A positive margin excludes. For the minimum margin μ, the next common cap is ⌊−μ/(2q)⌋. Subsequent caps are verified before use.

[Crosscheck.py](Crosscheck.py) evaluates the same certificates independently by transposing the coefficient arrays. The numerical discovery solver plays no part in verification. The upstream Lean results described in [JointProof](../../integration/JointProof.md) cover selected arithmetic and reduction interfaces. Neither these new graph deductions, the imported later witness floors nor the complete mask exclusion are formalised in Lean.
