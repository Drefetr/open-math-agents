# Order 67 · Matching contact counts at two tens

Use [the ambient bound](Order67ChargeEight.md) and [the updated nine table](Order67NineLimit.md). The two choices H and M from [the tie rule](Order67Matched36.md) have 28 through 35 residual edges by [the packing proof](Order67Finish36.md). The following tests apply to all ten profiles. In particular they eliminate every H profile at e = 35 with t = 15.

For the given ten v let S be its neighbourhood, R its residual, and Sᵢ and Rᵢ the respective counts of Q-degree 8+i. Try another ten x in each of those sets that contains a ten. Let δ = 1 if x is in S and 0 otherwise. Read the possible arbitrary-ten profiles of x from the same population of Q. Impose the bounds from H on neighbouring weight and M on residual edge count, and their exact tie rules if the given v is extremal. If x ties that extremum in both coordinates its profile must occur under the same convention.

If x sees n nines and m tens, the population of its neighbours other than v is

    D = (10 − n − m, n, m − δ).

Reject negative entries. For each degree class i the count cᵢ among those neighbours in S must satisfy

    max(0, Dᵢ − Rᵢ + [i = 2 and δ = 0]) ≤ cᵢ ≤ min(Dᵢ, Sᵢ − [i = 2 and δ = 1]).

These subtractions remove x itself. Write c for the sum of the cᵢ. In S, c is the edge codegree of vx and is between two and five. In R, c is between two and seven by enlargement and the residual minimum degree. If both links have at least 19 edges and x is nonadjacent with c ≤ 3, reject the case when the upper limits force every contact to be light, by [the two-contact](Order67Family37.md) and [three-contact](Order67LightPath.md) results.

Let L be the smallest possible c for a ten in R, and U the largest for a ten in S. Use these bounds only for a nonempty class of tens. An empty set of choices for a required ten is impossible. Every residual vertex has at least two contacts, and degree-four and degree-five caps apply at light and heavy positions respectively in the link at v. Thus

    2e ≤ 6R₀ + 7R₁ + (10 − L)R₂,
    2t ≤ 4S₀ + 5S₁ + U S₂.

These inequalities need no simultaneous realisation of the separate extremal contact counts. Apply the earlier matching test again and repeat to stability. Any true profile retains its actual witnesses.

At 35 edges the H and M lists reduce from 499 to the same 453 profiles. Exactly 12, 52, 92, 137 and 160 remain at t = 16 through 20 respectively. Across all sizes, the H table drops from 7,453 to 7,129 and the M table from 8,224 to 8,177. The arbitrary-ten and maximum-nine lists retain 9,454 and 181 rows. All counts are necessary conditions only.

    python3 -B contactDomain.py | cmp domainContact35.csv -
