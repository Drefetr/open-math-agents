# Private groups on a selected exterior

**Proved without finite hypotheses.** For a capped K₄-free host G with at
least 30 highs, every individual witness Q of support order N ≤ 26 has
M ≤ 123 edges and maximum degree at most 12. If M = 123, then N = 26,
every degree is at most 11 and 2n₈ + 3n₁₁ ≤ 12, where nᵢ counts degree i in Q.
The full first field of `Exterior41.Inputs` remains conditional on the
six finite propositions in [Checks](Table.lean). They concern five
degree and base-size pairs. The edge bound uses none of them.

## Consumers

Import `order67_lean.private41.Slack` for all the results below. The
namespace is `Erdos151.Order67.Private41`, with `Reduction` and
`Exterior41` open under `Erdos151.Order67`. The separate importing
[consumer](Consumer.lean) checks the expanded types, the constructor of
`Inputs` and boundary cases.

```lean
theorem edge123_direct {G Q : Host} (h4 : K4Free G) (cap : Cap G)
    (h : 30 ≤ highCount G) (w : Witness G Q) (small : order Q ≤ 26) :
    edges Q ≤ 123

theorem privateGroups {G : Host} (h4 : K4Free G) (cap : Cap G) (checks : Checks) :
    ∀ Q, Witness G Q → order Q ≤ 26 → PrivateInput G Q
```

[Private41.lean](Private41.lean) also exports `upperRow`, `upperCaps`,
`degree12`, `allCaps30` and `edge123`. The last two apply
`common_caps` with `room_of_30` and require `Checks`. Given the other
three fields, supply `privateGroups h4 cap checks` first in the
`Inputs` constructor. This is the argument needed by
[Transfer.lean](../exterior41/Transfer.lean) and then
[Room30.lean](../integration/Room30.lean). A bound on M alone cannot supply
the degree and multiplicity conditions in `AllCaps Q`. The prescription,
catalogue survival and price fields remain separate. This directory
does not establish the order-27 floor.

The local construction applies before or after completion. The high count
is used to obtain a good exterior for global conclusions. It is unnecessary
once a particular admissible exterior and colouring are given. No
identification of pre-completion and post-completion high counts is used.

## From a graph to one row

Fix the quantified Y, its inherited good colouring and its comparison F.
Use A = N_Q(v) and d = |A|. Q can have isolates. All contacts and labels
are ambient in G, including contacts absent from Q. For an anchor x,
`available` and the witness minimum degree give

    into G Y x ≤ 13 − degree Q x ≤ 5.

This is an inequality on the selected positions. There is no contribution
from omitted positions and no lower degree assumption on vertices of Y.

* [Choose](Choose.lean), [Singles](Singles.lean) and [Extension](Extension.lean)
  choose a maximum G-independent subset of marked singles at each anchor.
  Put j equal to the total selected, l equal to all marked singles
  (including the selected j), P equal to all bare singles, and r equal to
  the number of anchors with five marked singles. W is the union of the
  selected singles and the unreached positions and z = |W|. The same
  choices give singles = P+l, l ≤ 2j+r, 2l ≤ 5j and |Y|−z = reached−j.
* [Family](Family.lean) and `Pick.family` keep the bare groups Dₓ and
  the actual safety after extension. For every I ⊆ A an independent
  S inside W and those groups satisfies d+|S| ≤ 13+|I|. Indeed the
  remaining anchors see only their own independent marked selections.
  This uses `private_independence`. Safety itself is retained for the
  double test. Ambient bare edges rule out adjacency within a group.
* [Packing](Packing.lean) proves that an anchor with five marked singles
  has no bare single. Its unit and all bare singles are paid for by real
  incidences. The sum B = P+r is bounded by the sum of
  min(14−d,13−degree Q x), and by the same sum clipped at three plus
  Σ max(0,|Dₓ|−3). It is also at most `budget` = Σ max(1,|Dₓ|).
  `Packing.toRow` instantiates all five existential witnesses together.
* [Charge](Charge.lean) bounds Σₓ max(0,deg_Dₓ(y)−1) by 13−d−deg_W(y)
  for every y. The sum over W is at most (13−d)z−2e(W).
  [Ramsey](Ramsey.lean) and [Eighteen](Eighteen.lean) prove all the
  base bounds 17, 13, 8, 5, 2, 0 by graph arguments. No external Ramsey
  number or historical high-count interval is needed.

### The two choices at degree twelve

In [Double](Double.lean) the two vertices in W form an edge, since the
empty subfamily permits independence at most one. Each endpoint must
meet each double, since otherwise it extends an independent pair.
Triangle-freeness forces a perfect matching to each double.
The two open neighbourhoods restricted to W and the doubles are disjoint,
independent and each of size 1+t. Each can be joined safely to the same
12−t remaining anchors. At t ≥ 11 this is exactly `DoubleTest`.
The existing `double_groups` contradiction, together with
`Family.doubleBudget`, gives the actual count t ≤ 10 and B ≤ 22.

`Packing.twelveTwo` also proves clipped contacts ≥ 56. The weaker
allowance 24 gives just 54 and admits s = 6. At 22 the upper bound is
s ≤ 4. At d = 13 the construction first yields z = 0 and B ≤ 13.
The resulting demand 69 exceeds the capacity 65. The proof of
`degree12` therefore needs no prior rejection of thirteen.

## Kernel coverage and remaining cases

[Labelled](Labelled.lean) treats all 64 labelled four-vertex graphs for
d = 11. Reject a word only if a triple is independent or a triangle.
The kernel checks 18 distinct accepted words, with 3, 12, 3 of sizes
two, three and four edges. `Labelled.coverage` represents every genuine
labelling. `Labelled.extract` recovers the actual edge count e and gives
budget ≤ 30−2e. [Table](Table.lean) consumes `Labelled.bound26`.

[Shapes](Shapes.lean) uses 66 pairs 0 ≤ b ≤ n ≤ 10. A forbidden
pair requests b groups of size k+1 and n−b of size k. `extractShape`
chooses distinct actual anchors and trims their groups without changing
F or W. `shapeLimit` proves that each discarded pair contains its
forbidden shape. Removing the one-quad/nine-triple test fails the
arithmetic check. [Joint](Joint.lean) supplies two sound reductions.
`projectPair` allows all cross edges with disjoint masks. For the joint
tests `minimisePairs` retains one common subgraph with every edge at W
fixed, preserving all demands on at most two groups. Each retained cross
edge is essential to one demand, of size six at ten anchors. Every edge of
the original completion passes the triangle and charge tests in
`possible_of_edge`. This proves the independence check on the enlarged
graph is necessary.

| d | z | Proved bound on B or exact remaining dependency |
| --- | --- | --- |
| 8 | 17 | 21 given `dense17` and `three17` |
| 9 | 13, 12 | 18, 26 unconditionally by [Thirteen](Thirteen.lean), [Density](Density.lean) and [Cost](Cost.lean) |
| 9 | 11 | min(30, limited+3) given `dense17` and `pairs11` |
| 10 | 8 | 24 unconditionally by [Triple](Triple.lean) and [Quad](Quad.lean) |
| 10 | 7 | 30 given `joint7`. Three quads and two quads with four triples are excluded unconditionally by [Quad](Quad.lean) and [TwoQuad](TwoQuad.lean) |
| 10 | 6 | min(33, limited+3) given `joint6`. Five quads are excluded unconditionally |
| 10 | 5 | min(35, limited+5) given `joint5` |
| 11 | 5, 4 | 22, 26 unconditionally by [Eleven](Eleven.lean) and [Labelled](Labelled.lean) |
| 12, 13 | all | All table fields and the special double test are unconditional |

The other z values require no additional numerical clauses in the live
`Table`. In particular (8,16) uses the coarse 40 as in the Round 3 audit.
The exact remaining theorem is a term of `Checks`. The following six
propositions are still open in Lean. The source references below use
[Private.md](../../order67_unified_interval/integration/round3/Private.md),
[PrivateGroups.cpp](../../order67_unified_interval/integration/round3/PrivateGroups.cpp)
and [fortyTwo.cpp](../../order67_exclude44/fortyTwo.cpp).

1. `Seventeen.NoMasks` in [Density](Density.lean) closes the 17-vertex
   density step in the Round 3 charge argument. The proved lower bound is
   38. A base with at most 39 edges yields four masks on twelve vertices,
   an adjacent missed pair and (edges, width-three masks) among (20,1),
   (20,2), (21,2). Excluding these gives 40 via `Base.sharp`.
2. `Mask17.Test` in [Mask17](Mask17.lean) closes the single-group
   calculation for h = 5 in PrivateGroups. Low cost gives three disjoint
   masks. Rotate onto the missed set U. The remaining triples of sizes
   are 444 on five vertices with 2–3 edges, 443 on six with 3–5 edges,
   and 442 or 433 on seven with six edges. The test retains the actual
   completion with at least 40 edges as well as its minimal subgraph.
3. `Cheap.PairTest11` in [Cheap](Cheap.lean) handles four fours on
   eleven vertices with 15–18 edges. Each costs at least two and at
   least three for 15–16 edges. [Five](Five.lean) and `Cheap` use the
   first density step for two fives or a five with two fours. The remaining
   test is the relaxed pair check in PrivateGroups.
4. `OneQuad.Test` in [OneQuad](OneQuad.lean) is the joint search added
   by Private.py. One four and nine triples leave (edges, cost of four)
   among (8,3), (8,4), (8,5), (9,3). At least 5, 7, 9, 7 triples
   respectively have no charge on W or on the four. Each of these
   triples misses a degree-three centre.
5. `FourQuads.RefinedTest` in [Matching](Matching.lean) handles the
   four-quad test of fortyTwo. The (edges, leaves, degree-three vertices)
   profiles in [FourQuads](FourQuads.lean) are (3,6,0), (4,4,0),
   (5,2,0), (5,3,1). At three edges two groups of cost two cannot
   charge the same point. The full collision restriction holds even
   after minimisation.
6. `SixQuads.Test` in [SixQuads](SixQuads.lean) handles the six-quad
   test of fortyTwo on five positions with 2–4 edges. An isolate forces
   two edges. At least 2e−3 groups have cost one. The enlarged graph
   must pass the independence bound.

The two-quad search here only needs to exclude four additional triples
at z = 7. This suffices since b = 2 and n ≤ 5 imply b+n ≤ 10.
The stronger historical exclusion of two additional triples is unused.
The kernel proofs reach the stated restrictions on genuine configurations.
Enumeration of the remaining masks and simultaneous cross-edge choices
beyond these restrictions is outstanding.

## Direct edge argument

[Transport](Transport.lean) uses the proven bounds to give s ≤ 16, 15,
15, 12, 4 at degrees 8–12, where s is the sum of neighbouring witness
degree excesses above eight. This already gives `edge124`.
The only improvement needed for M ≤ 123 is s ≤ 14 at degree ten.
At z = 7 exclusion of three fours gives budget ≤ 32. At z = 6 it
suffices to show budget ≤ 34, so five fours would be necessary.

[FiveQuads](FiveQuads.lean) forces the base of six positions in this
case to be three disjoint edges. Five groups must pay at least two each,
with total charge at most twelve. At least three pay exactly two.
[Collision](Collision.lean) proves that another group sharing a charged
position with one of these must also pay on both ends of a different
matching edge. Consequently the cost-two groups charge disjoint pairs,
covering W. Each other group must pay at least four. This would require
at least 3·2 + 2·4 = 14. [Edge123](Edge123.lean) combines the two parts
as `noFive` and exports `edge123_direct`.

Summing 12(d−8)−18 ≤ d(d−8)−s over the support cancels the right side
by symmetry. Thus 12(2M−8N) ≤ 18N and M ≤ 123 by integrality.
[Slack](Slack.lean) retains the spare units at three degrees.
`populationBound` proves

    24M + 2n₈ + 3n₁₁ + 14n₁₂ ≤ 114N.

`boundary123` is the consequence stated at the top of this file.
All these bounds count edges of the individual Q, even if additional
marked edges exist on its support.

## For the 40-position Hall argument

[Coverage](Coverage.lean) exports `exterior40 h4 cap n good safe dis room`.
Here n is |Y| = 40, good is for the inherited marking on Y, and the
hypotheses on the actual safe anchor set A are disjointness from Y and
at most five neighbours in Y at each anchor. The output gives W and j
with a common `Packing` for that comparison and, writing q = 40−|W|,

    max(q, 2q−B) ≤ Σ_y∈Y min(2,deg_A(y)),
    5q ≤ 5·covered − 2l.

`pack`, `Packing.cover` and `Packing.table` work at general exterior sizes.
The last needs the stated slot bound and finite tests when exceptional.
There is no common marked root hypothesis in `exterior40`. Lean 17 must
supply its own neighbourhoods, the room and colouring facts and the Hall
argument. See [Coverage.md](../../order67_unified_interval/inactive_recurrence/Coverage.md)
and [Exterior.md](../../order67_unified_interval/critical_transfer/round5/Exterior.md).

## Reproduction

The starting branch tip and comparison were both
`02424758be60e12bb98985a76fb1b838c0d8c092`.
The checkout was fast-forwarded through
`2746c6e9dcff5eba1873382b86a20ce4f1bf4e73`. Changes in lower33,
floor125, histogram27 and r13survival did not change these imports.
The Round 17 archive was fetched outside the checkout at
`1a9cb153674c52b2dcffd1f548fa3be8e15a7915` using the incremental
bundle with both prerequisite commits, following manuscript §9.
The five research inputs in Round 3, inactive_recurrence and Round 5
had identical Git blobs. No archived proof was installed over a live file.

From the repository root with Lean 4.33.1 at
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, run

```sh
LEAN=/tmp/l03pin/bin/lean python3 -B order67_lean/private41/check.py
```

Set LEAN to the pinned executable on another host. The serial driver
uses a temporary LEAN_PATH, treats warnings as errors, checks that every
local Lean file is imported and audits the named transitive axiom reports.
It rejects any dependency outside propext, Classical.choice and Quot.sound.
The consumer tests both double budgets, degree thirteen, missing shape
tests, invalid labelled graphs and slope and order boundaries.
The final clean run took 96.719 s for 69 modules and 57 axiom reports.
An earlier build process was killed by the host. The entire serial check
was rerun from scratch without relaxing any checks.

For the independent historical regression, run

```sh
(cd order67_unified_interval/integration/round3 && python3 -B Private.py)
```

An isolated replay took 42.116 s. It reported 138 bases, 18 labelled
graphs, matching historical fortyTwo output, 319,575 lists at one quad
and nine triples, and agreement on 48 original floors and 522 crossing
floors. No generated data or search result enters the Lean imports.
These results do not discharge `Checks`.

| Regression source | SHA-256 |
| --- | --- |
| Private.py | `da0e8ef48c54b3d91b3e4227b8156ae091579d5183a7831e95d73bf33ef7a5f6` |
| PrivateGroups.cpp | `7ec7eda351baa602c61d673856e0a559b10567e01e7990d9e5d1a68e683d9329` |
| privateBases.cpp | `a80b1b2b5a5deb8ed7b3248afe5cea3db19a6e014613c725ccc07fd55a6397e9` |
| fortyTwo.cpp | `76fca8c417055e515917439d23714190b2c44007ee0747e82ce0711c7261e580` |
