# Exterior coverage with a single marked contact

Let A be the active set, 24≤a≤34. Write B for the number of internal bare edges, Z=e+2B for the full inner degree excess above eight, u for the total unused degree on A and m=D−e−u for the number of marked crossings. For every [price row](ContactPrices.csv) at order a,

    tZ + su + gm ≤ ca + R(67−a).

The R in this formula is a scalar price. All 196 inequalities can be used simultaneously. They hold in either the original or reduced noncolourable host with the stated critical and exterior inputs, applied separately to its own degrees. In particular at a=24 two of the inequalities are

    161Z + 112u + 28m ≤ 4494
    262Z + 189u + 61m ≤ 7813.

Thus e=24 implies D≤46 and e=22 implies D≤55. The integrated slack filter may use Z≥e. Imposing the actual bare count retains the stronger coefficient.

## Root scores and inputs

Use [the exterior estimates](../inactive_recurrence/Coverage.md) for the 67−a vertices outside A. For a safe d-set in A take the same score

    F = U w₂ + V(c₀ − 2l/5),

where w₂ sums contact multiplicities capped at two, c₀ counts reached exterior vertices and l counts marked singleton contacts. The imported private-group bounds give floors L(d) on F for d=8 through 13. Indeed if J marked singleton contacts were selected in that argument, q=c₀−J satisfies c₀−2l/5≥q. With z=67−a−q and C the tabulated cap on bare singles plus groups of five marked singles, w₂≥max(q,2q−C). Minimise over permitted z as in the function floor. All earlier dependencies for these caps remain applicable.

Apply the score to the neighbourhoods in G[A], which are safe. Each inner degree is at least eight and a vertex incident to an exterior edge has inner degree at most twelve. At a given exterior vertex list the inner degrees of its k contacts in A in increasing order, with sum D₀. Write j for the number of marked contacts, and m₀ for the sum of the first j degrees. The union of the corresponding inner neighbourhoods has size D₀−η at most

    C₀ = a−k + j [j≥2].

Indeed any contact lying in that union is adjacent to another contact and both exterior incidences must be marked. Thus if j=1 all k positions lie outside the union. This saves one position over the unqualified a−k+j bound. Among D₀ incidences at most 2η are hits of multiplicity at least two, hence at least (m₀−2η)₊ are marked singleton hits. The contribution to the summed score is at most (U+V)D₀ minus

    L₀(η) = Vη + (2V/5)(m₀−2η)₊ + U(D₀−2C₀)₊.

This saving is nondecreasing in η, so we may take η=(D₀−C₀)₊. For k=2 and j≤1 the contacts are nonadjacent. When a=24 the active set is spanned by a minimal witness since every witness has order at least 24. If either contact has degree at least ten then η≥2 by [the ambient degree argument](../inactive_recurrence/Boundary24.md). Indeed the degree is exactly ten, and the common neighbourhood in G[A] contains an edge.

In the remaining two-contact cases with j≤1 separate η≥1 from η=0. When η=0 the inner neighbourhood of a contact of degree d extends safely by its partner of degree v. Charge to that incidence

    (L(d+1)−L(d)−(U+V)(13−v))₊ / (13−d).

This is affordable from the excess of the score at this root over its floor. One new anchor adds at most (U+V)(13−v), and at most 13−d incidences at that root can be charged. No simultaneous enlargement is presumed.

## Exact pricing

[ContactPrices.py](ContactPrices.py) verifies that the savings plus charges at each exterior vertex are at least the sum of the prices p over its contacts, plus gj−R. It checks k from zero to five directly. For k≥6 average the inequalities 6(p_d+g)−R≤V(6d−a) over the k contacts. To reach k contacts, add k−6 copies of the averaged p_d+g≤Vd. The resulting bound is at most V(D₀−a), already covered by Vη.

Write w(d)=(U+V)d−p_d with p₁₃=0 and let σ be unused degree at each inner vertex. Summation and cancellation of the charges give

    gm ≤ R(67−a) + Σ_A [(13−d−σ)w(d) − L(d)].

For each d and σ the checker verifies that the summand is at most c−t(d−8)−sσ. Summing gives the claimed result. The prices were found by numerical linear programming. Verification uses only integers.

Run `python3 -B ContactPrices.py` from integration with assertions enabled. It checks 255,192 local cases plus the large-k and summation inequalities. In code, `_, table = ContactPrices.cuts()` returns the list of (t,s,g,ca+R(67−a)) at each order as table[a].
