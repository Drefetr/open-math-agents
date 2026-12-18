# Order 67 · Core excess at most 22

Under the [44-high hypotheses](Order67Exclude44.md), the core has at most **103 edges**. The argument uses the [new corrected coverage minimum of 80](Order67FortyTwo.md) at a safe ten-set.

By the [previous ambient bound](Order67ChargeEight.md), the excess B of the critical core Q and the ambient inner excess A satisfy B ≤ A ≤ 24. If B = 24 then A = B, so the ambient graph induced by the lows is exactly Q and all its edges are marked. We work under this equality assumption. Use a,b,f for the counts of eights, nines and tens, E = 115−A−z for the number of low-high edges, with z ≥ 0, and X for corrected coverage as before.

## Gains at low roots

Write X at each low neighbourhood as its minimum 56, 68 or 80 respectively plus a nonnegative gain. Let G be the sum of these gains.

* A nine v with a nonadjacent nine u sharing at most one neighbour in Q gains at least four. Adjoining u to the neighbourhood of v gives a safe ten-set, as its at most one edge to that neighbourhood is marked. Each of its at most four high incidences can increase X by at most two. Thus X at v is at least 80−8 = 72.
* A nine and an eight which are nonadjacent with disjoint inner neighbourhoods gain at least two and four respectively. At the nine use 80−10 = 70. At the eight use the safe nine-set minimum 68 to get 68−8 = 60. As in the earlier private-group argument this nine-set bound uses only safety, the size of the set and the five-contact cap at each anchor.

## Charging each high

For a high h write k for the number of low contacts, l for the number of them of degree eight or nine, D for the sum of their inner degrees, c for the size of the union of their inner neighbourhoods, and m for the number of roots reaching h only once by a marked edge. Its contribution to corrected coverage is Y = c−m/5. We claim

    Y ≤ 5k + 8 + 3(k−2)/5 − l + payment at h,

where payments are nonnegative and sum to at most G.

For k ≤ 1 use Y ≤ 10k. For k ≥ 4 use Y ≤ 23. For k = 3 the right side before payment is at least 20.6. Three independent contacts leave all three unreached, giving c ≤ 20. If all three contacts have positive degree among the contacts, their edges to h are marked. The number of single roots is at least 2c−D, so Y ≤ (3c+D)/5 ≤ 99/5. With just one adjacent pair the isolated contact is unreached and can account for at most ten single roots. Hence Y ≤ (3·22+D+10)/5 ≤ 106/5. If l ≤ 2 this suffices. If l = 3 then D ≤ 27 and the same bound gives 103/5.

For k = 2 the target before payment is 18−l. Adjacent contacts have both edges to h marked and Y ≤ 4D/5 ≤ 16. For nonadjacent contacts including a ten, their inner neighbourhoods overlap in at least two places by enlargement, giving c ≤ D−2 ≤ 18−l. For the remaining nonadjacent contacts the target is 16. Two eights meet it. A mixed eight and nine meet it unless their inner neighbourhoods are disjoint. Two nines meet it unless the overlap is at most one.

For a pair of nines in the exceptional case pay one from each nine. For a mixed exceptional pair pay one half from each endpoint. These payments cover the shortfall. An eight pays at most 5/2 in total, covered by its gain of at least four whenever it pays. A nine participating in any exceptional pair of nines gains at least four and pays at most four across all incidences. A nine paying only toward mixed pairs needs at most two in total, covered by the mixed gain. Thus no gain has been counted twice.

## Sum

The walk sum is at most 40a+36b+30f−8z and the sum of l is at least 5a+4b−z. Summing over 44 highs and cancelling G gives

    56a+68b+80f ≤ 40a+36b+30f−8z + 5E+352 + 3(E−88)/5 − 5a−4b+z.
    20A−f + 12z ≤ 444 + 3(E−88)/5.

But A = 24 gives f ≤ 12 and E ≤ 91. The left side is at least 468 and the right side at most 445.8. Hence B ≠ 24. Since B is even we obtain B ≤ 22. This deduction does not exclude A = 24 when B is smaller.
