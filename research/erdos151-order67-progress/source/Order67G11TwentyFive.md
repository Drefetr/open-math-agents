# Safe fourteen at twenty-five high vertices

The [two endpoint theorems](Order67G11TwentyFive.lean) in `Erdos151.Order67` concern a simple graph on 67 vertices. A bare edge lies in no triangle. A high vertex has at least six bare neighbours. A safe set contains no triangle and no bare edge.

```lean
safe_fourteen_of_at_most_twenty_five_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 25) :
    ∃ T, 14 ≤ T.card ∧ Safe G T

transversal_of_at_most_twenty_five_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 25) :
    G.cliqueTransversalNumber ≤ 53
```

The complement of a safe set meets every maximal clique of size at least two. The [preceding cutoff](Order67G11TwentyFour.md) leaves exactly 25 highs to consider. The proof assumes that all safe sets have size at most 13. Every vertex degree is then at most 13, because every neighbourhood is safe. The [completion step](Order67G11TwentyFiveAssembly.lean) adds bare edges between high vertices while preserving every earlier bare edge and the set of high vertices. In the resulting graph any two nonadjacent highs have a common neighbour.

## Two bounds at one root

Write d for the degree, b for the bare degree, t for the number of high bare neighbours, and h = d−b. Let λ be the sum of the [doubled contact values](Order67Generalisation12ContactObjects.lean) over the outsiders, which are the vertices outside the closed neighbourhood. Let σ be the unused part of the four-unit allowance summed over high outsiders. The [contact theorem](Order67G11TwentyFiveContact.lean) gives both bounds below at the same root. A pure root has d = b.

| Pure root | Lower bound on λ | Lower bound on λ + σ |
|---|---:|---:|
| d = 10, t ≤ 4 | 124 | 124 |
| d = 10, 5 ≤ t ≤ 6 | 122 | 124 |
| d = 10, t ≥ 7 | 122 | 122 |
| d = 11, t ≤ 6 | 146 | 148 |
| d = 11, t ≥ 7 | 146 | 146 |
| d = 12 | 164 | 166 |

Other roots use the [earlier contact bound](Order67G11StrongContact.lean). At a pure root x the neighbourhood S is independent. Let Z consist of the outsiders with zero bare neighbours in S. For y in S, let Pᵧ be those with y as their only bare neighbour in S. Their private deficit is mᵧ = 14−d−|Pᵧ|. Write L = ∑ mᵧ. Counting zero, one and multiple contacts gives

```text
λ = 4(66−d) − 2d(14−d) + 2L − 4|Z|.
```

* At [degree ten](Order67G11TenRootConclusion.lean) an outsider with no ordinary neighbour in S gives λ ≥ 136 by [inserting one edge](Order67G11TenRootInsert.lean). Otherwise 2|Z| ≤ L+11, improving to L+10 for t ≤ 4. For |Z| ≤ 12 the [extra allowance](Order67G11TenRootClip.lean) at high outsiders gives 124 when t ≤ 6. Larger sets are covered by the incidence bounds.
* At [degree eleven](Order67G11ElevenRootSix.lean) at least six zero-contact outsiders give λ ≥ 148. For t ≤ 6 and fewer outsiders, failure of the clipped bound forces |Z| = 4 or 5. The [four-vertex proof](Order67G11ElevenRootSmallFour.lean) bounds the bare degrees of the anchors of saturated vertices. In the [five-vertex proof](Order67G11ElevenRootSmallFive.lean) a relabelling of the actual induced graph on Z transfers the incidence and capacity inequalities to the [finite check](Order67G11ElevenRootFiniteFive.lean).
* At [degree twelve](Order67G11TwelveClipBase.lean) failure forces |Z| = L = 2 and at least ten full private pairs. The [two outsiders](Order67G11TwelveClip.lean) z and v must share the same two anchors T. Each requires 4+7b(z) ≤ b(v)+∑ₐ∈T b(a), and the reverse inequality holds after interchanging z and v. The [disjoint private sets](Order67G11TwelveClipBudget.lean) give ∑ₐ∈T b(a) ≤ 2+b(z)+b(v), contradicting the sum of the two requirements.

Only low roots pay [rebates](Order67G11TwentyFiveLedgerSlack.lean) from σ. The extra allowance used at a high root is therefore available in full, as checked by [the per-root inequalities](Order67G11TwentyFiveGap.lean).

## Triangle-free comparisons

Write W = ∑ᵥ (3(dᵥ+bᵥ)−leafBonusᵥ), with the [leaf correction](Order67G11LeafData.lean) evaluated at the chosen retained size. The [two-deletion bound](Order67G11Pair.md) controls a triangle-free comparison using degree weights that vanish below degree ten. The sums Φ below are over original high vertices, using original bare degrees.

| Weight | b = 10 | b = 11 | b = 12 | b = 13 |
|---|---:|---:|---:|---:|
| Φ odd | 1 | 3 | 5 | 7 |
| Φ square | 1 | 4 | 9 | 14 |
| Φ triangle | 1 | 3 | 6 | 9 |

If the marked edges admit a good two-colouring, the [same comparison](Order67G11TwentyFiveColourFits.lean) has an edge count e ≥ 326, satisfies 12e ≤ W and bounds Φ square. For e = 326 the square bound is 78. For e = 327 it is 115. For e ≥ 328 the coefficients ignore the square term. The [colourable proof](Order67G11TwentyFiveColour.lean) uses six sets of coefficients to cover all three cases at every possible count of vertices with b ≥ 11.

## When a good colouring is impossible

Let A be the union of the active vertex sets of the critical subgraphs of the marked graph. It is nonempty, contains at least 21 vertices and consists of low vertices. Its internal marked degrees are at least eight and their total excess above eight is [at least eight](Order67G11LiveEight.lean). Put

```text
E = ∑ᵥ∈A (hᵥ−8)         T = |A| + E
u = |{v ∈ A | hᵥ ≥ 9}|   D = ∑ᵥ∈A (5−bᵥ).
```

E uses the full marked degrees. The internal excess, which only counts neighbours in A, may be smaller. The [outside supplement](Order67G11TwentyFiveOutside.lean) is paid only for marked neighbours outside A. The difference saves at least eight times the minimum active supplement in the [signed sum](Order67G11TwentyFiveSigned.lean).

The [deletion argument](Order67G11Surge.lean) and [selection theorem](Order67G11TwentyFiveReduction.lean) establish one of the following requirements. The table groups the twelve rows of the [finite input](Order67G11TwentyFiveRequirements.lean). In the first two lines e is the comparison edge count truncated above at 314, and a hit means a vertex of A with (d,b,t) = (13,5,3).

| Condition | Required inequality | Additional information |
|---|---|---|
| E ≤ 15, hit | 10W + 42E + 15u ≥ 3(10(36+4e)+137) | Φ triangle ≤ 53, 70 for e = 312, 313 |
| E ≤ 15, no hit | 42W + 63E + 24D ≥ 126(40+4e) | Φ triangle ≤ 59, 76 for e = 312, 313 |
| 16 ≤ E ≤ 27 | 100W + 126T + 165E + 144u + 246D ≥ 394812 | Add 1200 on the right if Φ odd ≥ 61 |
| 28 ≤ E ≤ 49 | 100W + 186T + 270E + 249u + 189D ≥ 402060 | Add 1200 on the right if Φ odd ≥ 61 |
| E ≥ 50, T ≤ 99 | 30W + 60T + 108E + 51u + 66D ≥ 122478 | |
| E ≥ 50, T ≥ 100 | 3T ≥ 300 | |

For [small E](Order67G11SurgeSmall.lean) one deletion suffices, E ≥ 8 and E+u ≥ 13. The no-hit case selects a vertex of minimum bare shortfall. At intermediate E the [extra payment](Order67G11SurgeBonus.lean) uses the fact that deleting j low vertices reduces Φ odd by at most 10j. For 1 ≤ j ≤ 6 the odd bound at the minimum comparison size, even after adding 10j, is at most 60. A larger odd sum thus forces one more comparison edge. The same sequence of deletions gives both the ordinary and stronger bounds.

The [new finite cover](Order67G11SurgeCover.lean) treats E from 16 through 51. It covers 2,148,722 initial tuples and uses 2,111 cells in its four later levels. For E ≥ 52 the [previous cover](Order67G11TideCover.lean) suffices.

## Closing the proof

The [physical score](Order67G11TwentyFivePhysical.lean) is evaluated at one family of links and retained sets. Its nonnegative sum follows from the two contact bounds, the matching degree weights and a satisfied requirement. If a price is disabled its coefficient must vanish. The signed price on the hit profile is only permitted in a no-hit case, where its actual sum is zero.

There are 26 possible counts of vertices with bare degree at least eleven. The [35 sets of coefficients](Order67G11TwentyFiveCases.lean) cover 12 × 26 = 312 cases. The local checks cover 6,800 ordinary rows and 1,631 active rows per set. In the exact integer replays the largest upper bound is −7,197,746 for the noncolourable cases and −7,197,640 for the colourable cases. These bounds use the individual certificate scales. Strict negativity contradicts the graph inequality in either case.

## Numerical checks

From the repository root run the following eight replays for this extension. The [audit driver](Order67G11Audit.lean) checks the imported proofs and prints the theorem types independently of the Python replays. No solver output, G15 hypothesis or external numerical assertion is needed as an assumption of either endpoint.

```powershell
python -B Order67G11PairVerify.py
python -B Order67G11TenRootFinite.py
python -B Order67G11ElevenRootFinite.py
python -B Order67G11ElevenRootFiniteFive.py
python -B Order67G11SurgeCheck.py
python -B Order67G11SurgeRender.py
python -B Order67G11TwentyFiveVerify.py
python -B Order67G11TwentyFiveColour.py
```
