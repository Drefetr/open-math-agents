# Safe sets at twenty-four high vertices

Let G be a K₄-free graph on 67 vertices. An edge is bare if it lies in no triangle. A vertex is high if its bare degree is at least six. A safe set contains no triangle and no bare edge.

The [original-graph theorem](Order67G11TwentyFour.lean) says that if at most twenty-four vertices are high, G has a safe set of size at least 14. The complement of this set meets every maximal clique of size at least two. In the namespace `Erdos151.Order67` the declarations are

```lean
safe_fourteen_of_at_most_twenty_four_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 24) :
    ∃ T, 14 ≤ T.card ∧ Safe G T

transversal_of_at_most_twenty_four_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 24) :
    G.cliqueTransversalNumber ≤ 53
```

By the [preceding theorem](Order67G11BeyondFourteen.md#twenty-three-highs), only the case of exactly 24 highs needs a new proof. Suppose that all safe sets have size at most 13. Then every degree is at most 13. The proof uses the same definition of a [physical link and its retained set](Order67Generalisation12SharedRoot.lean) as the [thirteen-high argument](Order67G11Proof.md). The branches for colourable and noncolourable marked graphs each fix their own family of these choices once.

## Contacts at roots with only bare edges

First [add edges](Order67G11Spare.lean) between distinct nonadjacent high vertices with no common neighbour until no such pair remains. Each new edge is bare, creates no triangle and leaves every previous bare edge bare. The set of high vertices is unchanged. Every safe set of the enlarged graph is safe in the original graph, so the same cap holds.

Consider a vertex x of degree d whose incident edges are all bare. Its neighbourhood S is independent. Among the 66−d other vertices outside S and distinct from x, let Z consist of those with no bare neighbour in S. Let Pᵧ consist of those whose unique bare neighbour in S is y. Put mᵧ = 14−d−|Pᵧ| and L = ∑ᵧ mᵧ. Each mᵧ is nonnegative because (S ∖ {y}) ∪ Pᵧ is safe.

An outsider with b bare neighbours in S contributes min(4, 2b) to the [doubled clipped contact](Order67Generalisation12ContactObjects.lean). Thus the sum is

```text
4(66−d) − 4|Z| − 2∑ᵧ |Pᵧ| = 4(66−d) − 4|Z| − 2d(14−d) + 2L.
```

At [degree twelve](Order67G11PureTwelve.lean), 2|Z| ≤ L+2 gives 164. At [degree eleven](Order67G11ZeroFloor.lean), 2|Z| ≤ L+4 gives 146. The [other degree cases](Order67G11TwentyFourFloor.lean) use the earlier contact bound. The separate [degree-ten lemma](Order67G11AnchorTen.lean) requires |Z| ≤ 9 and is unused here.

For d = 11 the [small case](Order67G11PureSmall.lean) handles |Z| ≤ 5. In its tight five-vertex case the private groups Pᵧ need at least 51 incidences with Z while the total capacity is at most 50. For |Z| ≥ 6, G[Z] has no independent triple because such a triple could be added to S. It is K₄-free and has at most eight vertices. The following short enumeration has an explicit coverage proof.

1. The [catalogue](Order67G11ZeroAtlas.lean) covers 15, 9 and 3 representatives on six, seven and eight vertices respectively. The [physical reduction](Order67G11ZeroLocate.lean) supplies a relabelling for the actual Z.
2. For each y in S let Jᵧ be the vertices in Z adjacent to y. An edge is supported at y if both ends lie in Jᵧ. The [local test](Order67G11ZeroCheck.lean) and its [graph interpretation](Order67G11ZeroPhysical.lean) charge twice an edge's price for unique support and once per support for repeated support. A supported edge therefore contributes at least twice its price. At y the charge is at most 48mᵧ, so the price sum on any set of supported edges is at most 24L.
3. In a counterexample L ≤ 2|Z|−5. The [finite check](Order67G11ZeroMoney.lean) forces supported edges with total price above 24(2|Z|−5), or returns six distinct vertices inducing an octahedron or containing two disjoint triangles with all six edges supported. The [octahedral estimate](Order67G11ZeroOcta.lean) and the [structure](Order67G11ZeroPrism.lean) and [incidence count](Order67G11ZeroHorizontal.lean) for the two triangles exclude both exceptions.

## Two uses of the contact bounds

In the [colourable case](Order67G11TwentyFourColour.lean), combine the deficiencies of the two triangle-free comparisons, the width estimate from recolouring stars, the weighted deletion bound and the contact sum. The lower bound is 1,304 times the width coefficient. An upper bound from the [local scan](Order67G11TwentyFourColourScan.lean) is smaller by 18,856,722 in the same integer scale.

For the noncolourable case, two refinements improve the local estimates.

* Write h for the number of marked neighbours at a root and k for the size of the retained independent set in the saturated link F. If h ≥ k+3 and F has minimum degree at least three, then e(F) ≥ 3k by independence. Every vertex sees the other h−1 vertices in at most two steps. Thus ∑ᵥ dᵥ² ≥ h(h−1), whereas dᵥ² ≤ (k+3)dᵥ−3k for 3 ≤ dᵥ ≤ k. This [second moment estimate](Order67G11TwentyFourMoment.lean) gives 2(k+3)e(F) ≥ h(h−1+3k). If a degree is below three then there is a degree-two vertex and e(F) ≥ 2h−5+(h−3−k)². The [combined bound](Order67G11TwentyFourLink.lean) takes the minimum of the two alternatives and keeps the existing lower bounds as well.
* If a is the number of high bare neighbours of y, use the price index min(13, a + 2·[y high]). Each high marked neighbour accounts for four units in the [clipped contact count](Order67G11TwentyFourClip.lean). The [signed sum](Order67G11TwentyFourSigned.lean) uses these units before applying the convex price bound for the same chosen link. This retains the effect of the subtraction even when the resulting contribution is negative.

## The deletion alternatives

In a remaining vertex set R, let the [live set](Order67G11Live.lean) be the union of active sets of all edge-critical noncolourable marked graphs supported in R. Labels are inherited throughout. Every live vertex has at least eight marked neighbours in the live set and hence at most five bare neighbours. A nonempty live set contains the support of a [critical graph with at least 21 vertices and 88 edges](Order67G11CriticalCore.md).

Use d, b and h = d−b for original degree, bare degree and marked degree. At the start let

* t count live vertices, and u count those with h ≥ 9,
* E = ∑(h−8) and D = ∑(5−b) over the live vertices, with T = t+E,
* W = ∑(d+b) over all vertices,
* W′ = W − ∑[leafBonus](Order67G11LeafData.lean)(d,b,k)/3 over all vertices.

The [graph reduction](Order67G11TwentyFourReduction.lean) proves at least one of the following inequalities. The implementation multiplies the inequalities by three to stay integral.

| Case | Lower bound |
|---|---|
| A | 25W′ + 31E + 10u + 6D ≥ 32,446 |
| B | 30W′ + 23T + 12E + 18u + 18D ≥ 39,806 |
| C | 25W′ + 13T + 20E + 17u + 15D ≥ 33,132 |
| D | 30W′ + 20T + 36E + 17u + 22D ≥ 40,826 |
| E | T ≥ 100 |

For T ≤ 99 the deletion argument keeps the **internal** excess e = ∑(hᵢₙ−8), where hᵢₙ counts only marked neighbours still live. Even initially e may be smaller than E. The [initial certificate](Order67G11TideStart.lean) must work for every legal e ≤ E with the same t, E, D and u. In particular it cannot replace e with E.

At a deletion write y = 5 minus the remaining bare degree of the selected live vertex and q for a lower bound on its internal marked degree minus eight. Removing the vertex yields a [payment](Order67G11TideChoose.lean) of at least 36−4y+2q after the leaf adjustment. Among the selection rules is one using the shortfall after subtracting the internal excess. If c live vertices disappear, the next shortfall is at most the present one plus 5−2y. The [transition](Order67G11TideSpec.lean) also bounds the drop in internal excess. The proof checks all permitted successor states. When no live vertex remains it uses the triangle-free comparison bounds. The [induction on R](Order67G11TidePath.lean) translates any such closed family of bounds to a graph inequality. The [initial application](Order67G11Tide.lean) gives W′ ≥ v for the certified integer v.

The [finite cover](Order67G11TideCover.lean) handles 3,110,625 initial tuples in 2,116 boxes. The six later levels contain 3,858 cells. The [independent integer replay](Order67G11TideCheck.py) checks 32,777 moves and 133,770 nonempty references to successor cells. The [Lean verifier](Order67G11TideGuide.lean) checks a split or a local rule at each node and the bounds on its references.

## Contradiction

Call a vertex heavy if b ≥ 11. The [twelve sets of coefficients](Order67G11TwentyFourCases.lean) cover all five alternatives and every heavy count from 0 to 24. In each of the 125 cases at least one set supplies a strictly negative upper bound. Each local check covers 8,431 profiles, including 1,631 for live vertices. The least margin in the [integer replay](Order67G11TwentyFourVerify.py) is 1,881,045. On the actual graph the [sum](Order67G11TwentyFourPhysical.lean) is nonnegative by the contact bound, the signed sum, the retained-set incidence identity, the star inequality and the satisfied alternative. The contradiction finishes the proof. No G15 input or unproved numerical bound is required.

## Checking the numbers

These commands run the six additional checks at this cutoff. They use Python's standard library. The checks include comparison with generated Lean data. The source files also give proofs of coverage, interpretation on actual graphs and the final implication.

```powershell
python -B Order67G11ZeroAtlas.py
python -B Order67G11ZeroPrices.py
python -B Order67G11TwentyFourColour.py
python -B Order67G11TwentyFourVerify.py
python -B Order67G11TideCheck.py
python -B Order67G11TideRender.py
```

## Frozen verification through twenty-four highs

The [verification archive](Order67G11TwentyFourVerification.tar.gz) records Git revision `f74588564e61fbe4ecdfd76a6ebc85f7c5fa7ce6`. Lean 4.33.1 compiled all 577 project sources, including the audit driver, in an initially empty output directory. After an interruption, the build script checked the hashes of sources, imports, objects and logs before continuing in the same directory. The audit covered 576 imported project modules and 22,389 declarations. The 32 exact types include both original-graph conclusions for every cutoff from 13 through 24 and the eight conditional and closed stage signatures. The only reported axioms for the endpoints were `propext`, `Classical.choice` and `Quot.sound`. All 45 archived arithmetic logs matched a fresh replay.

| File | SHA-256 |
|---|---|
| Archive | `7e1bed369bb64b6ff6f81d9460dd2f38dce62817f47c8e7fd8fbb9351781119c` |
| manifest.json | `eed2ba4e020b9a250da249a2e403b5a14ebed0f3f0331ca0477a3e85671a28c1` |
| logs/Order67G11Audit.log | `4b81a40b34fb29dc017076ea67bbfa52ad4fec856faeb711b4f5a59dc0e8a7c3` |

The first command checks the archive and reruns the arithmetic. The remaining commands give a fresh source build with the [library prerequisites](Order67G11Proof.md#reproduction) and archived reductions.

```powershell
python -B Order67G11Evidence.py --archive Order67G11TwentyFourVerification.tar.gz --sha256 7e1bed369bb64b6ff6f81d9460dd2f38dce62817f47c8e7fd8fbb9351781119c --replay
New-Item -ItemType Directory -Force .local/g11-record24
tar -xzf Order67G11TwentyFourVerification.tar.gz -C .local/g11-record24
python -B Order67G11Rebuild.py --revision f74588564e61fbe4ecdfd76a6ebc85f7c5fa7ce6 --target Order67G11Audit --out .local/g11-recheck24 --reductions .local/g11-record24
python -B Order67G11Evidence.py --build .local/g11-recheck24 --archive .local/g11-recheck24.tar.gz --replay
```
