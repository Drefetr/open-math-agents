# Order 67 · Core excess at most 18 in the maximum-nine case

Assume the [44-high hypotheses](Order67Exclude44.md) and maximum degree nine in the critical core Q. Let b be the number of nines. It is even, so to prove b ≤ 18 we need to exclude 20 and 22. This proof treats both directly. Suppose b is 20 or 22, giving three eights or one eight respectively. By [the common-neighbour result](Order67IndependentNine.md) and the edge codegree minimum, **any two vertices of Q with at least one nine have at least two common neighbours**.

Use core neighbourhoods as safe sets in the ambient graph. Each is a subset of an ambient neighbourhood, which is triangle-free and has no bare edge. This permits extra low edges outside Q. Write E for the number of ambient high-low edges, so E ≤ 115−b. Indeed there are at most four high contacts at a core nine and five at a core eight. For any low root, let w, c, m, j, q and P have the meanings from [the private-group argument](Order67TenWalk.md), with anchors now the core neighbours. We sum only the corrected coverage Y = c−m/5, without the walk count w. Always Y ≥ q = c−j.

## Private groups at a safe nine-set

There are nine anchors. For W of size 44−q and any i private groups, the independence number in F on their union is at most 4+i. Applying this to the neighbours of any y in W gives

    Σ_A max(0,d_A(y)−1) ≤ 4−d_W(y)

by the same argument as for ten anchors. The sum is over private groups A. Each has size at most five. Let r be the number of anchors with five marked singles, each therefore having an empty private group. We use w ≥ 2q−P−r as before.

At q = 32 the graph on W has twelve vertices and independence number at most four. The check below gives a total of at most eight on the right side summed over W. Each group of size three or four uses at least one or four units respectively and a group of size five is impossible. Charging at least its size minus two for each nonempty group therefore gives

    P ≤ 2(9−r)+8,    w ≥ 38+r.

For a nine let h count its neighbours of degree eight. We have w ≤ 36+h. Thus if h ≤ 1 the case q = 32 is impossible.

We always have q ≥ 31. Indeed every vertex of W has degree at most four and at most eight nonneighbours in W, since the latter form a triangle-free graph with independence number at most three. At q = 31 the graph on W has order thirteen and is four-regular. Each vertex therefore sees at most one member of any private group. Delete any vertex of W. On the remaining twelve vertices the same independence bounds hold, so three members of any one group must cost at least one unit by the twelve-vertex check. They would cost zero. Thus P ≤ 2(9−r), giving w ≥ 44+r, impossible since w ≤ 39.

Consequently a nine contributes Y ≥ 33 for h ≤ 1 and Y ≥ 32 otherwise. An eight contributes Y ≥ 27 by the [earlier q bound](Order67Exclude44.md). Let H count the nines with h ≥ 2. Counting the edges between eights and nines gives H ≤ 12 when b = 20, and H = 0 when b = 22. Summing over the roots yields

    Σ Y ≥ 27(23−b) + 33b − H.

## Summing instead over highs

For a high with k low contacts write l for the number of those contacts that are eights. Its contribution y to the same sum is the union size c' of their core neighbourhoods minus one fifth of the marked-single count m' among the low roots. We have y ≤ 4k+8.

* For k ≤ 1 or k ≥ 4 use min(9k,23).
* For k = 2 use the two common neighbours if either contact is a nine, and the sum of degrees otherwise.
* For k = 3, if the contacts are independent in Q, they are all unreached, so c' ≤ 20. Otherwise let D be their total degree in Q. If each has positive degree among the three, all their edges to the high are marked and y ≤ (3c'+D)/5 ≤ 96/5. If exactly one pair is adjacent then c' ≤ 22. The isolated contact accounts for at most seven single roots if any of the three is a nine, since it shares at least two neighbours with some other contact. Thus m' ≥ 2c'−D−7 and y ≤ (66+27+7)/5. With three eights instead use (66+24+8)/5.

This proves Σ Y ≤ 4E + 352. At b = 22 the lower bound is 753 while the upper bound is at most 4 · 93 + 352 = 724. This excludes 22.

Now b = 20. Put z = 95 − E ≥ 0 and define the nonnegative slack at each high as δ = 4k+8−y. Then

    741−H ≤ Σ Y = 4E+352−Σδ = 732−4z−Σδ.

Since H ≤ 12 this forces z = 0, H ≥ 9 and Σδ ≤ H−9. There are exactly 15 high incidences with eights and Σ(k−2) = 7.

## Counting the three eights

Each pair of eights has at least H−8 common nines. Indeed each of the H nines missing one of the pair must see the third eight, which has degree eight.

If H = 9, every slack vanishes. All highs have two or three contacts, since the other bounds are strict. No high with two contacts sees an eight. With one eight and one nine the union has size at most 15, and two eights share at least one neighbour. No high with three contacts can see all three eights, because the union of their neighbourhoods has size at most 24−H. There are only seven highs with three contacts, accounting for at most fourteen incidences at eights.

If H ≥ 10, some pair of eights has at least four common nines by pigeonhole. Write x for the remaining eight. At every high,

    l ≤ δ + k−2 + [the high sees x].

For k ≤ 1 and k ≥ 4 the bound follows directly from y ≤ min(9k,23) and l ≤ 3. For k = 2 with l = 1 the union has size at most 15. With l = 2 it has size at most 14 since H−8 ≥ 2. For k = 3, the claim is immediate for l ≤ 1 or for l = 2 including x. If l = 2 excluding x then the two eights have union size at most 12 and the remaining nine adds at most seven, giving δ ≥ 1. If l = 3, the union has size at most 24−H.

Summing gives 15 ≤ H−9+7+5, so H = 12. Now all 24 incidences of eights are with these twelve nines, each seeing exactly two eights. Every pair therefore has at least four common nines. The indicator can be dropped from the last inequality by using the same union bound whichever pair occurs. For l = 3 the stronger bound 24−H = 12 suffices. This gives 15 ≤ 3+7, a contradiction.

## Replay of the twelve-vertex check

At a minimum-degree vertex of F[W] the degree d is three or four. The upper bound follows from independence of its neighbours. Its nonneighbours have independence number at most three and therefore order at most eight by R(3,4) = 9. Generate the triangle-free graphs on these 11−d positions of independence number at most three as in [the ten-set check](Order67ChargeEight.md), obtaining 3 and 9 graphs respectively at orders eight and seven.

Adjoin the d independent neighbours of the root, assigning each an independent mask of at least d−1 nonneighbours in nondecreasing mask index, with repetitions allowed. Require all degrees between d and four. For every independent subset of the nonneighbours, count how many neighbours can be added and enforce independence number at most four. The 77 resulting labellings may include isomorphic copies.

For each private group size from three through five, try nondecreasing lists of independent masks into W with repetition. Reject any violation of the available capacity 4−d_W(y). For every independent subset X of W, its size plus the number of masks avoiding X can be at most five. The same tests apply to partial lists. The check asserts the capacity and incidence bounds used above. Each output line gives the labelling index and total available capacity, then for each size the pattern count and minimum charge, with −1 for an empty class.

    g++ -O3 -std=c++17 twelveGroups.cpp -o /tmp/twelveGroups
    /tmp/twelveGroups | cmp twelveGroups.txt -

This deduction is computer-assisted. It has no new Lean formalisation.
