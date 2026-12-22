# Pure exterior with 110 marked and three bare edges in A

Use the [reduced assumptions](../../README.md). Write k for the number of contacts of an exterior vertex in A, N for the number with k ≥ 3, and u for the total ambient degree shortfall on A. Every edge incident to the pure exterior Y is bare. The internal degree sum on A is 226 and the cut size is K = 99−u. We give two deductions. The first rules out 27 cheap vertices (k ≤ 2), including the profile with 27 twos and 15 threes. The second independently excludes u = 3 by the incidence calculation, and quantifies why those same prices leave slack at u = 0.

## Concentration at 27 cheap vertices

An independent exterior set is safe. By the [eight bound](Eight.md) there is no independent eight of cheap vertices. Their induced graph is triangle-free, so each vertex has at most seven cheap neighbours. By [PureSix](PureSix.md) every independent six of cheap vertices reaches at least eleven distinct vertices of A.

Suppose there are 27 cheap vertices. Every independent cheap triple extends to an independent cheap six. Indeed each of the three has at most five cheap neighbours private to it relative to the triple, as these are independent and miss the other two roots. Thus the union of their cheap neighbourhoods has size at most (3·7 + 3·5)/2 = 18. At least six cheap vertices remain outside this union and the roots. Three of them are independent by R(3,3) = 6.

If three cheap vertices see the same active, they are independent by bareness. They reach at most four actives, and the three added vertices can reach at most six more. This contradicts eleven. Thus each active receives at most two cheap incidences. Also there is no zero-contact vertex, since it has at least nineteen cheap nonneighbours, containing an independent five by R(3,5) = 14. Any two one-contact vertices must be adjacent, since an independent pair extends by an independent four among at least 27−2−14 = 11 avoiding cheap vertices, using R(3,4) = 9. The resulting six would cost at most ten. Triangle-freeness now bounds the number of ones by two. Hence there are at least 2·27−2 = 52 cheap incidences against capacity 2·25 = 50.

## Independent check at u = 3

This check uses the [111-edge exchange proof](../../../edge111/Order67Hall111.md) and its [verifier](../../../edge111/Verify.py), without the stronger six bound above. We spell out the changes to the accounting. At an active v let d be the internal degree, b its internal bare degree, t = 13−d the exterior capacity and σ the local shortfall. The **actual** number of incident exterior rows is t−σ, with 0 ≤ σ ≤ t and Σσ = u. By [Local](../../../../critical_transfer/round3/Local.md), d ranges from eight to twelve. We have Σ(d−8) = 26, Σ(t−σ) = 99−u.

Use the score W, its floor f, the gains g, row loss ℓ and prices p of the linked proof. Set rᵥ = W(N(v) ∩ A) − f(d). The gains remain valid using capacities for partner exterior degrees. In the enlarged-anchor comparison the upper bound on the increase in W is nondecreasing in each chosen degree. The chosen free partners can simply be taken in order of capacity. For the special case of two free partners of capacity five at d = 8, the original proof applies if both degrees are five. Otherwise the two-partner estimate gives at least 75−2·9+1 = 58, enough for the same gain. The distinct-partner and other comparison arguments are unchanged.

For each row use the original cost

    c = 2 − (11/4)[k≥3] − Σ p(d) + ℓ + Σ g/t.

The gain is zero outside k = 2,3. At active v add the incidence remainders (rᵥ−g)/t on its t−σ actual slots, and add the separate amount

    σ (2d − p(d) − 15 + rᵥ/t).

These amounts are nonnegative since 2d−p(d) ≥ 15. Together the rᵥ terms now sum to rᵥ once. Using Σ W = 2 Σ d(t−σ) − Σ ℓ and t(2d−p(d)) + 22(d−8) − f(d) = 23, the total before allowances is

    25·23 + 42·2 − 22·26 − 15u − 11N/4 = 87 − 15u − 11N/4.

The four shapes in order are the matching, two-edge path plus an edge, three-edge path and star. The doubly blocked pairs are those with a single common active neighbour joined to both by bare edges. Add the original row allowances to c. For the matching there is none. For the two-edge path plus edge, allow 3/4 on affected twos, one on tight threes and 1/4 on other threes. Tight means loss equal to the sum of contact degrees minus 22. For the three-edge path use 1/2 per affected row and for the star one per affected row, even when there are two blocked pairs in the same three. Their total allowances are bounded respectively by 0, 4, 3, 4 using exterior capacities. With N = 15 and k ≤ 3, the two-edge path plus edge bound improves to three by the same argument in Section 4 of the linked proof. It uses only capacity bounds, the cheap-set counts and the weaker six theorem. No equality of exterior degrees to capacities is required.

Now N ≥ 15 by the eight bound and R(3,8) = 28. The original row check verifies nonnegative adjusted costs for k ≤ 3. At k ≥ 4 use d−p(d) ≥ 7 and ℓ ≥ Σ d−25+k, giving cost at least 8k−23−11/4 ≥ 25/4. At u = 3 the budget with the largest unrestricted allowance is at most 87−45−165/4+4 = 19/4. Thus every k ≤ 3. Also N ≥ 17 makes the budget negative.

[Pure.py](Pure.py) imports the original price checks, then verifies the new centre inequality for N = 15,16. Denote the old incidence value by x, and the old local coefficients by a. At every centre require

    Σ (x + (rᵥ−g)/t) + σ (2d−p(d)−15+rᵥ/t)
      ≥ a[b] + a[4]·ones + a[5]·twos + a[6]·(d−8) + σλ.

The sum runs over the t−σ slots. The old concentration restrictions are used, including the bound on distinct zero-intersection partners. At fixed rᵥ take the least incidence payment in each category and test every multiset of size t−σ. The left side increases with rᵥ, so the individual gains, distinct-partner thresholds and zero suffice. At σ = 0 the inequality is tested directly. Over all σ > 0 the least feasible upper bound on λ is used, allowing negative coefficients. This verifies a single rate simultaneously for all centres and all placements of the shortfall.

For j zero rows let o = N+u−15−2j be the number of ones. The number of twos is 42−N−j−o. Summing the centre lower bound uses the bare-degree histogram, these row counts, 26 units of excess and u units of shortfall. Compare with the adjusted budget after subtracting 2j. At u = 3 the minimum gap over j is strictly positive in all cases.

| Shape | λ at N = 15 | Gap at N = 15 | λ at N = 16 | Gap at N = 16 |
|---|---:|---:|---:|---:|
| Matching | 1/12 | 49/12 | −1/140 | 53/10 |
| Path plus edge | 1/36 | 31/24 | −1/156 | 50/39 |
| Three-edge path | 0 | 3/2 | −1/68 | 73/34 |
| Star | 0 | 21/20 | −1/60 | 163/90 |

## Comparison at K = 99

For the profile with 27 twos and 15 threes, u = 0 and the unadjusted budget is 183/4. The same rational prices give the following results **before** the new concentration argument.

| Shape | Adjusted budget | Centre lower bound | Unused budget |
|---|---:|---:|---:|
| Matching | 183/4 | 107/24 | 991/24 |
| Path plus edge | 195/4 | 29/6 | 527/12 |
| Three-edge path | 195/4 | 21/4 | 87/2 |
| Star | 199/4 | 29/5 | 879/20 |

The price inequality alone does not exclude this profile. The independent-triple extension and distinct reach of eleven above give the contradiction. Run `python3 -B Pure.py` with assertions enabled and compare with [Pure.txt](Pure.txt). Its gap column is lower bound minus budget.
