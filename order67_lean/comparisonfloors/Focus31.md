# A catalogue-free alternative at 31 original highs

**All even excesses at H = 31 are covered**, conditionally on the graph inputs below, Theorem 2, Table 5, elementary comparison improvements and the two cap-eleven improvements of Structure.md. For e = 18–24 run `python3 -B order67_lean/comparisonfloors/Focus31.py` with g++ supporting C++17. Add `--write` to regenerate Focus31Inputs.csv. The script checks source and archive hashes, constructs the columns, checks the entire debt range and verifies integer residuals with the original family multiplicities. The compressed JSON keys give e, the method, lower and upper T, then lower and upper D. Floating point search proposed the numbers. No optimizer or numerical tolerance is used in verification.

| Method | T | D | Columns | Corrected numerator |
|---|---|---|---:|---:|
| plain | 27–35 | ≥24 | 40,375 | −9,997,510,406 |
| parity | 27–28 | 18–23 | 35,348 | −15,674,176,903 |
| donor | 32–35 | 20–23 | 34,174 | −43,578,465,304 |
| slack | 32–33 | 18–19 | 23,135 | −116,601,589,193,947 |
| slack | 34 | 18–19 | 22,382 | −41,757,594,170,381 |
| plain | 35 | 18–19 | 21,698 | −11,623,199,966,213 |

The first table covers e = 18, with 1,224 distinct pairs including surplus orders 29–31 in the first plain case. The following table completes the range up to e = 24.

| e | Method | T | D | Columns | Corrected numerator |
|---:|---|---|---|---:|---:|
| 20 | plain | 27–36 | ≥24 | 40,532 | −9,997,510,726 |
| 20 | select | 27–31 | 20–23 | 31,335 | −51,256,324,716 |
| 20 | donor | 32–35 | 20–23 | 30,448 | −43,578,465,326 |
| 20 | plain | 35–36 | 20–23 | 25,286 | −11,623,199,955,287 |
| 22 | plain | 27–36 | 22 | 23,311 | −11,403,316,945 |
| 22 | plain | 27–36 | ≥23 | 40,542 | −9,997,510,726 |
| 24 | plain | 27–36 | ≥24 | 40,532 | −9,997,510,726 |

There are 5,319 distinct (e,T,D) triples across both tables. Overlap at e = 20, T = 35 is harmless. The script does not establish the graph-to-column implications in Lean.

## Domain

Work in the K₄-free host of order 67 with Cap and noncolourable marked graph. Only complete among existing highs. Keep all restriction labels. Use the inherited graph facts in order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30/Order67Lower30.md, with the following additional hypotheses.

* Use the conclusion of Exterior41.original_floor30 for this initial host. This requires privateGroups, failure, survival and prices in Exterior41.Inputs on the qualifying reduced hosts specified in Room30.lean. Every witness Q thus has order s ≥ 27. Use Lower33.RankBound and the strict density 2F > s from TenPrice.md for each witness, where F = Lower33.exc Q. If F ≤ 16, then s ≤ 31 and 64s ≤ 102F is impossible. Thus F ≥ 18 by parity.
* Write A for the union of supports, T = |A| ≤ 36 and J for the induced marked graph on A. As in §2 of Order67Lower30.md an omitted active vertex gives an intersecting witness with cut at least eight across the first support. Every omitted vertex has internal degree at least eight. Consequently either Q spans or e = Lower33.exc J ≥ F+8. This argument also gives strict density on the union. Lower33.atLeast18 applies. For e ≤ 24 every witness spans, so deleting any active vertex gives a colourable inherited marked graph. For e = 18, Lower33.skipMiddle and T < 2e leave T in {27,28,32,33,34,35}.
* Set D = ∑ₐ(5−b) on A. The marked crossing count m satisfies D−e = m + ∑ₐ(13−d). Full excess is e+m. Put R = {x in A with b = 5} and P = |R|. Counting nonfives gives T−D ≤ P ≤ T−⌈D/5⌉. Each x in R has eight internal marked neighbours and zero marked crossings.

## Common rows at e = 18–24

Use Verify.py in the same directory as Order67Lower30.md, including the profile, contact, dense-count and maximal-link inputs of §§3–4. In particular the weighted score is 87W′−3∑θ(b)+3L against 87·1336. Here θ is 6,16,30,44 at 10–13 and zero below. Every active deletion is terminal. For internal degree 8+q and y = 5−b its shifted cost is 29(16+4y−2q)+14(5−y) = 534+102y−58q. This retains the original LiveDeletion.md bound before the optional weakening in Floor.cpp. Take the better of a minimum-y vertex and averaging all active vertices. It suffices to use

    L = terminalLoss[1] + 534 + min(102⌊D/T⌋, ⌊(102D−58e)/T⌋).

For the plain rows use variant 000 with first terminal loss 293. Else use the same arithmetic with T₁₁ at 47–49 at least 168,180,192 and T₁₂ at 51 at least 178. This implies T₁₂ at 57–60 at least 248,261,276,290 and first loss 276. See Structure.md and Early.md for the comparison inputs and slope optimisation. Neither choice needs Table 15.

At each high root x take u = r+a original active vertices lost to its closed neighbourhood. If u > 0 the remainder is colourable. Otherwise one additional active deletion suffices and removes at least 16 width, since its eight internal marked neighbours are still present. Thus the summed-root row uses the penalty min of 4T₁₂(66−d−z)+16z for 0 ≤ z ≤ [u = 0]. This is exactly AllHigh.py at its e = 18 setting. No order floor on a new host is assumed.

Use the **cent**, **rece** and **recv** rows of order67_lower33/Boundary.md, taking the units to count actual ordered distance-two pairs in marked links. These rows count crossing incidences and use the critical ten-edge bound on each active link. Neither step depends on there being 32 highs. For D ≤ 23 apply the profile filters of §1 and the **hinc** argument of §3 of order67_lower33/Order67Lower33.md with i₀ = 36−T_min. Namely Z = i₀−(b−t−r)−[inactive low] is nonnegative, and an exterior vertex with exterior marked degree j has at least (j−Z)₊ high marked neighbours. Crossing degree g is at most D_max−e, as is g+13−d at an active vertex. For D_max ≤ e+1 there are no crossings, since each crossing belongs to a triangle with another crossing.

## Donor and selection rows

**Donor.** Here P ≥ 1 and P ≤ U = T_max−4. Apply the candidate omission argument of §3 of Order67Excess16.md and Boundary.md. For f(i) = 2(i²+T₁₂(65−i))−66i and F(w) the minimum paired sum at degree sum w, the decreases G(w) are nonincreasing with minimum 38. Now G(18) = 58 and F(18) = 76. Thus the omission allowance remains 126, since 2·58+(58−38)/2 = 126. The root term becomes 8·58+5·76−76 = 768. With candidate charge c, bare-neighbour term B and marked high-high count M_HH as in Boundary.md, use U(−∑(F+c)+126M_HH−768) ≥ ∑_{x in R} B(x). The bare-neighbour charges use the recomputed differences.

**Selection.** Use §§2–4 of Order67Lower33.md with 36 lows, retaining the weighted score independently. The starting inactive set has order at most nine, so use the proper four-colouring input of Order67Lower32.md. Use the covering and single-link extension checks, Inactive.md at seven earlier inactive neighbours, and StartSix.cpp for i₀ ≤ 6. The uniform order argument applies with i₀ = 36−T_min. Both choices of θ below are convex with increments through 14, so the saving for each unit of insertion surplus avoided is at least 116−14 = 102. In place of the pointwise 564 use min(58i+f(i)−θ(i)) = 560. The new constant is 29·1336−(66·560+29·36−70) = 810.

* **Parity** uses the original θ. Here P ≥ 1, and J minus x in R has an odd number of edges. Take the smaller active colour twice. When D ≤ 22, m ≤ 4 gives the bipartite crossing conflict argument. At D = 23 use the single-selection crossing bound for m ≤ 5, allowing an extra copy. Thus add 3·810−174[D < 23] on the cut column. The bare-neighbour deduction uses 42/P ≥ 1.
* **Select** keeps the same θ at e = 20. Use the smaller active colour twice with no parity deduction, so the constant is 3·810. Here m ≤ 3 and the same crossing conflict argument applies.
* **Slack** uses θ = 6,18,32,46 at 10–13 in the selection only. There are no crossings. Use opposite active colours and the disjoint active and exterior root deductions of ExteriorSlack.md with N = T_min−D_max, U = T_max−4, K = 16 and path weight t_z. This argument requires the live-eight density, nonbipartite link bound and single-spoke extension inputs there. The code verifies that all differences used are at least eleven, recomputes the fee and checks the active path estimate. The degree-thirteen pointwise extra is 566−560 = 6, giving the same pure-vertex deduction. Clear denominators by 14NU and move the constant 30NU·32 to the target.

These are arithmetic certificates conditional on the stated graph arguments, including the finite link and selection facts. They do not rely on the exclusion of 32 highs or on any later reduction.

## Full excess and the remaining internal excesses

Run `python3 -B order67_lean/comparisonfloors/Focus31Tail.py`. This uses the historical H31full and H31e48 prices and the four new integer vectors in Focus31Tail.json.gz. The same archive, hash, search and verification conventions apply, with keys now the inclusive excess endpoints. The full-excess price forces e+m < 103, hence even e ≤ 102. The other five checks cover all 36,855 triples with 27 ≤ T ≤ 36, even 26 ≤ e ≤ 102 and e ≤ D ≤ 5T.

| Range | Columns | Corrected numerator |
|---|---:|---:|
| Full excess | 21,419 | −180,976,367 |
| 26–28 | 41,817 | −49,238,488,540 |
| 30–36 | 44,207 | −30,890,134,181 |
| 38–40 | 41,577 | −182,109,679,871 |
| 42–46 | 42,622 | −35,633,911,471 |
| 48–102 | 62,567 | −121,630,603,811 |

The argument for this table requires the **individual original witness** hypotheses of the domain section. An initial inequality on e alone would be insufficient. In a restriction with the inherited marked labels, each minimal noncolourable marked subgraph is an original witness, since minimality tests the same edge subsets. In particular the original order bound, rank and strict witness density give s ≥ 27 and F ≥ 18 for this very witness. A nonempty current live union then has 27 ≤ t ≤ 36. If a witness misses any live vertex, another surviving witness through that vertex intersects it since 2·27 > 36. The cut and minimum-degree argument above applies entirely inside the current union. Consequently the **current** internal excess e′ satisfies e′ ≥ 18 and 2e′ > t. No safe-cap or high-count hypothesis on a restriction is invoked.

This justifies the two size substitutions in the child loops of LiveDeletion.cpp and the tests at every state. Use its weighted recursion with the strict cut, the nine-link test and the original shifted payment. No surviving step loses more than 36−27 = 9 live vertices. The script substitutes the full cap-twelve comparison array at 41–66, the cap-thirteen checks and the independently recomputed weighted terminal losses, including all integer roundings. The comparison input uses the two cap-eleven improvements of Structure.md throughout. Focus31TailInputs.csv lists terminal arguments and the retained summed-root arguments. The unused historical high-root columns are dropped for e ≥ 30. The **cent**, **rece** and **recv** arguments do not require spanning and are used through e = 46.

At e = 26–28 retain AllHigh.py as a separate row. For the extra **average** row at e = 26–40 apply All31Simple.md with the following strengthened bounds. For a high root x, Dₓ is D plus the sum over its neighbours of rᵧ−[y in A](5−bᵧ). Deleting the closed neighbourhood leaves a live set, if any, of debt ≤ Dₓ and excess e₀ ≤ e_max−g(rₓ+aₓ), where g is 0,8,14,16 at 0,1,2,≥3. Select a first live deletion by maximum retained width. By the same averaging, its payment is at least

    36 + (2e₀−4Dₓ)/t₀ ≥ 36 + (8−Dₓ)/6

since Dₓ ≥ e₀ ≥ 18 and t₀ ≥ 27. The second payment, if needed, is at least sixteen. If the upper bound on e₀ is below 18 or below 26, at most zero or one additional deletions respectively suffice. Otherwise the upper bound is at most 40. After the first deletion, a nonempty child has e′ ≤ 32. By StrongerDeletion.md its eight- and nine-designations total at least 8t−4e′ > 2t. Some vertex receives at least three. Deleting it forces at least four live losses, so a surviving state would have excess at most 32−16 < 18. Thus at most two deletions suffice. With this upper bound on z, the new row uses

    min_z(24T₁₂(66−dₓ−z) + 96z + 128[z > 0]) − Dₓ

and the original All31Simple.md summation over all high roots. The changed 128 is 6(36−16)+8. The numerical proofs remain conditional on the contact, deletion, selection and graph facts stated here, and on the comparison floors used after removal of the two catalogues.

## Transfer of the tail to 32 highs

Run `python3 -B order67_lean/comparisonfloors/Focus32Tail.py` under the same hypotheses on the original host at H = 32. Its current live unions have size at most 35, so the preceding proof for 27 ≤ t ≤ 36 and the same deletion table apply. The historical UpperPrices.json full-excess vector gives e+m < 104. Thus e ≤ 102 by parity. For even 48 ≤ e ≤ 102 use its tail vector on the 32-high model with 35 lows and this new weighted deletion table. The 59,599 columns give corrected numerator −40,238,857,302. There is no summed-root or selection row here. See Focus32Mid.md for the separate lower slices at 32 highs.
