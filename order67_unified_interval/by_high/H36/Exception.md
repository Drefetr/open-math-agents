# H36-A27 excludes the lone spanning record

From `order67_unified_interval` run `python3 -B by_high/H36/Check27.py`. The checker uses integers and rational arithmetic. This argument is outside Lean.

The unique Round 17 (critical_transfer/round17/README.md at the comparison revision) row is
`(H,a,E,D,e,j)=(36,27,34,46,34,1)` with mask `1 << 88`. Every minimal marked witness spans A by the imported order floor. The 125-edge floor at order 27 forces each to equal both the union and the induced marked graph, since both have 125 edges. Write B for the number of internal bare edges, u for total degree slack on A, c for the marked cut from A, and m for the number of mixed highs. Then

    c = D−e−u = 12−u,       0 ≤ u ≤ 12,
    bare cut = 5a−D−2B = 89−2B.

The exterior consists of all 36 highs **and four inactive lows**. We give a short contradiction independent of the private-group tables, then a separate coverage check on every surviving degree population.

## A small marked cut forces many mixed highs

Use [the signing reduction](../../integration/MiddleAudit.md) in the complete reduced host. It gives diameter at most two and forbids a nonempty partial signing of marked edges with both signs present on each touched triangle. Diameter and maximum degree thirteen give minimum degree six, so every inactive low has positive marked degree. Every vertex with positive marked degree has at least five marked neighbours, since otherwise its triangle-free marked link could be bipartitioned and the spokes alone signed. Mixed highs have marked degree five to seven.

Take S to consist of the n = 4+m exterior vertices of positive marked degree. Write P for the sum of their marked degrees. All their marked neighbours outside S lie in A. We prove the weak form of [minimal-family peeling](../../inactive_recurrence/round5/Peeling.md)

    P+c ≥ 8·4 + 9m,          P+c ≥ 9n if n ≤ 8.

For a current nonempty subset of S, sign all marked edges incident to it, requiring both signs on every triangle meeting it. Choose an inclusion-minimal inconsistent subfamily of these constraints. Let T be the current vertices appearing in the subfamily. At x in T consider the link formed by the family triangles through x, of order h with l positions outside the current set. A family variable occurs at least twice, since a lone occurrence can be satisfied by choosing the opposite of another signed variable in that constraint. Thus the link has minimum degree two. It is triangle-free by K₄-freeness and nonbipartite, since a bipartition would restore the spokes after solving the family away from x. For any bipartition leaving just one edge uncut, **both** its endpoints must be outside the current set. Otherwise that edge has a sign, and choosing the polarity opposite to it on the two corresponding spokes restores every constraint.

For h = 5,6,7 the minimum numbers of positions forced outside this way are 5,4,2. The checker starts with a shortest odd cycle and adds each other vertex with any independent set of earlier neighbours. This covers all the links, with 1,5,86 cases respectively after the minimum degree filter, counting repetitions. It tries every cut up to complementation. Thus h+l ≥ 9 at mixed highs. At inactive positions h+l ≥ 8, improved to nine if n ≤ 8 since then h−l ≤ 7.

Remove T only from the current set. The decrease in the sum of marked degrees plus the marked cut equals twice the number of internal marked edges of T plus twice the number from T to outside the old current set. This covers the sum of h+l on T, as each internal family spoke ends in T. Iteration proves both inequalities with all markings unchanged.

For 4 ≤ n ≤ 8, Turán gives

    9n ≤ P+c ≤ 2c+2⌊n²/3⌋ ≤ 24+2⌊n²/3⌋ < 9n.

Consequently m ≥ 5.

## The same exterior cannot pay for a single deletion

Use w = 2b+h for bare and marked degrees b,h in the host. Put

    θ(0…13) = (0,0,0,0,0,0,0,0,0,0,6,16,30,44),
    φ(w) = [θ(⌊w/2⌋)+θ(⌈w/2⌉)]/2,    g(w) = 29w−φ(w).

Let G be the sum of g, the comparison score of [Proof.md](../../integration/Proof.md). A has total width 18·27−46−u ≥ 428, so some active has w ≥ 16. Delete a maximum-weight active. All witnesses span A, hence the inherited marked remainder admits a good colouring. Keep all inherited bare edges together with either colour in turn. Each comparison graph is triangle-free and has no independent fourteen. At order 66, summing the closed-neighbourhood bounds gives

    Σᵢ [2(i²+T₁₂(65−i))−66i] ≤ 0

over its vertex degrees i. Indeed deletion of a closed neighbourhood removes the sum of the neighbours' degrees and leaves independence at most twelve. The checker uses the imported [overlap edge floors](../../integration/deletion.py) at orders 52 through 65. Adding 58i−θ(i) to the bracket gives at least 564 at every i. Since the two degrees at a vertex sum to its inherited w and θ is convex, the score after deletion is at least 66·564. Active vertices have w ≤ 18, so their penalty vanishes. At least eight marked neighbours of the deleted active are active too. Every other unit of neighbour weight lost reduces the penalty by at most seven. This proves

    G ≥ 66·564 + 58·16 − 7(16−8) = 38096.

For the reverse bound use these pointwise inequalities checked over the entire degree range.

| Class | Upper bound on g |
|---|---|
| Pure high | 534 + 44(b−9)₊ |
| Mixed high | 522 + 26 + 29(7−h) |
| Inactive low | 522 + 29(8−h) |

The active contribution is 522a−29(D+u). Summing the table on the **same** exterior gives

    G ≤ 522·67 + 44·88 + 12(36−m) − 29(46+u)
        + 26m + 29(32+7m−P)
      ≤ 38292 − 44m − 58u ≤ 38072.

This contradicts the deletion lower bound. More generally at r inactive lows the peeling proof gives P+c ≥ 8r+9m, whence G ≤ 522·67+44X+12H−29e−44m−58u. Each additional unit in the marked boundary bound saves another 29.

## Independent coverage audit

Use [Coverage](../../inactive_recurrence/Coverage.md) and the [first Hall price](../../hall/Order67HallStreams.md) with all 40 exterior vertices. The exterior admits a good inherited colouring since it has only four low vertices and a witness uses at least 27. Internal degree d at an active counts all edges including bare. Its inner neighbourhood is safe and its anchors each have at most five exterior contacts. For such a safe set let w₂ count exterior contacts clipped at two per exterior vertex, C the number reached and L the number met only by a single marked edge. The imported finite private-group caps give respective floors for 12(w₂+C−2L/5) at sizes 8 through 13 of

    576, 696, 828, 936, 1080, 1284.

We retain a positive marked cost in the Hall calculation. For one exterior vertex touching k actives with inner degree list d and j marked contacts, write s for the sum of this list. The inner neighbourhoods occupy at most 27−k+j positions because every bare contact misses the other contacts. The repeat count beyond one is at least η = (s−27+k−j)₊. At most twice the repeat count of marked hits can disappear from the singleton count, or once if j=1. Thus an admissible lower bound on the loss from 24s is

    12η + 12(s−2(27−k+j))₊ + (24/5)(sum of j smallest d − λη)₊,

where λ is one if j=1 and two otherwise. The combined expression is nondecreasing in the repeat count. At two bare contacts use instead the smaller of 24 and the sum of the two insertion payments from the first Hall proof. With at most one shared inner neighbour, each partner extends the other inner neighbourhood unless a bare edge blocks it. At a contact of degree d with partner of degree p, charge the positive part of the next floor increment minus 24(13−p), divided by 13−d. The charges are covered by the actual excess over the floor. In the blocked case the one repeat already pays twelve. Reserve twelve more for each of at most 10B exceptional exterior vertices.

The checker tests every sorted list of length through thirteen and every marked count. Loss plus payments and the exception allowance cover the sum of the contact prices (7,22,27,27,−65) in degree order from eight through twelve, plus 108j/5 minus 30. With individual slack σ and price p(d), the active contribution (13−d−σ)(24d−p(d)) minus the floor is at most 349−269(d−8)−185σ−4[d=11]. At d=13 there is no exterior contact. Summing as in the first Hall proof, using Σ(d−8)=34+2B and reserving 120B, yields

    269·34 + 418B + 185u + 108c/5 + 4(n₁₁−2B)₊ ≤ 10623.

Here n₁₁ is the witness population at eleven. At most 2B of these vertices can change inner degree. For **each** of IDs 41, 51, 52, 53, 54, 62, 63 and 64 (critical_transfer/round17/Populations.csv at the comparison revision) the surviving pairs under this inequality alone are B=0 with u=0…7, B=1 with u=0…4 and B=2 with u=0…2. The checker tests all u=0…12 with c=12−u in the independent score contradiction above. No feasibility claim follows from the sixteen coverage pairs per population. The exclusion uses neither these coverage prices nor the specific choice of witness degree population.
