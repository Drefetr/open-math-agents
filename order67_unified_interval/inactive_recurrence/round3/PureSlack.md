# Simultaneous exchange with slack and internal bare edges

Assume the reduced 42-high case with **all highs pure**. Allow arbitrary internal bare count B and degree slack u. Put Z = e+2B and N equal to the number of highs with K ≥ 3. The extension of [TopExchange](TopExchange.md) below yields

    9512 Z + 6692 u + 1448 N + 824 k₀ ≤ 293908 + 1696 B [B≥2].

For B = 0 the [six- and seven-label restoration](Restore67.md) further gives

    9512 e + 6692 u ≤ 260604.

At B = 1 use N ≥ 20 by [Bare7](Bare7.md). Thus e = 26 would require B = 0, u ≤ 1. For B = 2,3 use the imported N ≥ 15 from [EightThree](../closure43/EightThree.md). In the first inequality one can replace N by max(N,41−Z−u). This also excludes e ≥ 22 for B=4.

## Local proof

Use only L = 5 in TopExchange so there is no restriction on the number of triples. The two incidence prices coincide. At v pad the exterior incidences with σ = 13−deg(v) fictitious nontriples with empty partner lists. Using b = 13−d as an upper bound on the contact count of an added anchor still permits all the tests. In particular the bound on c′−c from an individual anchor uses I−bⱼ+r, depending only on the **other** capacities. Subtract the fictitious prices a(d,())σ. Since the actual sum of D′ falls by Σ dσ, we can add to the left side

    Σ ((U+V)d − a(d,()))σ ≥ 6621 u.

Call a contact dirty if it is incident with an internal bare edge. Such a vertex has internal degree ≥ 9, hence at most four exterior incidences. At a pair or a triple allow an insertion if the partner has no common internal neighbour with the centre, or has just one and is clean. In each permitted direction the insertion and the use of unchosen partners in W are safe. Other directions need no insertion. For every high with K equal to two or three, [PureSlack.py](PureSlack.py) checks every assignment of dirty contacts and every pair intersection truncated at two. With no triple intersection the pair sum lower bounds η. With one triple position, increase every pair count to at least one and subtract one from the sum. With at least two triple positions use η ≥ 4. In every case impose η ≥ Σd−25+K as before. The old R values hold unless at least two contacts are dirty, in which case both R+636 and R+212 times the number of dirty contacts suffice. Here the latter means adding 212 per dirty incidence to R. For B = 1 they cannot both be dirty as the neighbourhood of a pure high is independent. For B ≥ 2 there are at most 8B dirty incidences and thus a total credit of 1696B suffices.

For K ≥ 4 use no partners. At K = 4 the same enumeration applies. At K ≥ 5 the total price less loss is at most K R₁−V(9K−25) ≤ R₄. In fact at K ≥ 4 the bound is at most R₂−1377(K−2). Now R₀ = R₂−142−824, R₁ = R₂−71 and for K ≥ 3 the corresponding upper bound is at most R₂−1377−71(K−3). Summing and using ΣK = 125−Z−u gives the first inequality. For the alternative replace the K ≥ 3 bound by R₂−1377(K−2). At K = 0,1 keep the same prices. This charges 1448 for each unit of Σ(K−2)₊, which is at least both N and 41−Z−u, and leaves the 824 charge at zero.

## Restoration refinement

When B = 0 it suffices to consider e+u ≥ 26, since 9512·25 < 260604. By Restore67 there are at most 22 cheap highs with K ≤ 2. If every cheap high had K = 2 then ΣK ≥ 84+20, impossible. Thus there are at most 20 cheap highs. For N ≥ 23 the first bound suffices. At N = 22 there are at most five with K ≤ 1. Since 2k₀+k₁ ≥ 84+22−(125−e−u) ≥ 7, at least two have K = 0. Their penalty 2·824 exceeds the missing 1448, proving the second bound.
