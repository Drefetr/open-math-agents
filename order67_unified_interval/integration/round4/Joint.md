# From the comparison checkpoint to the live catalogue

The exact lookup key throughout H = 42 is (E,e,D,B,u,m5,m6,m7) with bit X of a positive mask. Start at the [comparison projection](Stages42.csv) labelled edge110. Read both specialist deltas on the same 588 keys and verify the input bits and the subset property. Intersect at each key. The transfer does not condition on which edges belong to a particular minimal witness.

| Test in order | (E,D) | (E,e,D) | Histograms | Histogram/X pairs | (E,e,D,X) |
|---|---:|---:|---:|---:|---:|
| Comparison | 106 | 198 | 15,652 | 330,234 | 6,645 |
| Four bare edges | 106 | 198 | 15,451 | 324,369 | 6,528 |
| Also pure B ≤ 2 | 106 | 198 | 15,436 | 323,703 | 6,510 |
| Also the uniform price and profile checks | **105** | **196** | **9,798** | **220,986** | **6,390** |

## Applicability beyond e = 20

At H = 42 the whole exterior consists of highs. Keep the exact mixed degrees 5,6,7 and their counts. The rate and profile arguments in [Prices110](Prices110.md) only use the induced edge count in K = 125−e−2B−u and M = 19770+102B−660(e+2B)−450u, plus the upper bound e ≤ 22 in restoration. The support order, degree bounds, comparison colouring and inherited labels are unchanged. The unrestricted incidence check uses no cap on the number of bare edges in the price calculation. The additional inputs have the following domains.

* At B ≤ 4 charge at least 15 vertices with k ≥ 3 using the [new safe-eight proof](../../hall/edge110/round4/four_bare/Restore.md). At larger B use zero in that term.
* If exactly one mixed high is present, c is its entire marked degree and k ≥ c ≥ 5. The [odd-cycle argument](../../hall/edge110/round4/four_bare/Mixed.md) increases the loss by 300 and leaves all pure incidence payments valid. Subtract 300 once from the budget in each separate test. No distinguished-spoke fee is added to this test.
* At B = 2,3 use the [weight recursion](Recursion110.md) with total limits 105 and 103 respectively, since e ≥ 16. For the seven floor at B = 2 use [TwoBare](../../critical_transfer/round3/TwoBare.md). The other imported floors there and the new B = 2 cost-18 bound hold since e+2B ≤ 28 and e ≤ 22. The longer lists of 237 and 1,689 profiles agree between the two recursions. At fixed K, the count L of clipped positions and overflow R = K−H′ must satisfy 0 ≤ R ≤ 9L. When the 27 cheap vertices include six of cost at most one the profile is impossible, exactly as in the original proof. Here L+R can reach **ten**. The e = 20 cutoff of six is not reused.

[Streams.py](Streams.py) first tries the six rates and records the first kind of failure as rate25. It next checks the exact remaining capacities, reporting profile25 when every profile fails. These tests remove respectively 1,129 and 4,509 histograms and 24,735 and 77,982 pairs. Among these, only three rows are at e = 20. They have B = 3, u = 3, D = 28, (m5,m6,m7) = (1,0,0). The budget before the odd-cycle correction is 1566. Already 1170 + 102·5 − 168 + 300 = 1812 exceeds it. The three rows carry 84 bits in total.

[Confirm.py](Confirm.py) independently implements the forward search over the 267 distinct degree populations. It starts with the two-degree cost calculation. For the signed corrections it tracks used last-class count i and total excess z above three. A prefix fits (L,R) if i ≤ L and z−i ≤ R. A prefix with z > 10 cannot fit any profile. At each step minimum costs are taken independently for the six rates, and at each exact (marked total,i,z) for the signed calculation. Keeping a smaller cost with identical indices preserves every subsequent continuation. All 15,436 decisions agree with the top-down search.

There is also a shorter proof for the c = 5 branch at **e = 22**. The historical pricing step reduces any positive marked cut to one mixed high with c = 5. Since k ≥ 5, its marked price needs no private-group payment there. Applying the same odd-cycle correction gives a total of at least 1170 + 102·5 − 168 + 300 = 1812 against M = 1596. This bypasses the distinguished-spoke test altogether. The [older proof](Saturation.md) and its checks remain in the replay. No row is removed twice.

## The two lost records have short certificates

Put J = L+R. Every marked contact is at a mixed high, hence c ≤ 3m+J. In each line below the lower bound on J already exceeds its maximum on the checked profiles. The four lines exhaust the input rows of the two records.

| E | e | D | B | u | K | c | m | Rows | J required | J available |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 16 | 16 | 57 | 2 | 2 | 103 | 39 | 11 | 9 | 6 | 3 |
| 16 | 16 | 57 | 3 | 0 | 103 | 41 | 10 | 20 | 11 | 10 |
| 18 | 18 | 55 | 2 | 1 | 102 | 36 | 11 | 3 | 3 | 2 |
| 18 | 18 | 55 | 2 | 2 | 101 | 35 | 11 | 1 | 2 | 1 |

The four remaining rows at (E,e,D) = (16,18,57) still support (16,57). Only (18,55) leaves the state projection. The detailed record masks at H = 42 are recomputed by OR after every intersection. No mask is filled in between its endpoints.

## Live residual

| Induced e | States within layer | Histograms | Histogram/X pairs | (E,e,D,X) | X−E = 63 histograms |
|---:|---:|---:|---:|---:|---:|
| 16 | 41 | 6,507 | 142,544 | 1,492 | 6 |
| 18 | 77 | 2,922 | 68,938 | 2,504 | 4 |
| 20 | 78 | 369 | 9,504 | 2,394 | 0 |

At e = 20 only B = 3 remains. Each E retains 123 histograms, 26 D values and 3,168 histogram/X pairs with X ≥ 85. For u = 0,1,2,3 the total histogram counts are 234,114,18,3. There are 12 pure histograms (501 pairs), one per (E,u), and 357 mixed histograms (9,003 pairs). In particular all three rows at u = 3 are pure. There is no claim of joint realisability. At smaller H the corresponding structural restrictions use [separate degree choices](Reprice.md). Neither the small-bare pure-host contradiction nor the B = 4 all-high contradiction is applied wholesale there.
