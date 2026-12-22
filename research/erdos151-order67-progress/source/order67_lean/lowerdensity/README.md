# Critical cuts, spanning and strict density at 30–32 original highs

Import `order67_lean.lowerdensity.Main` and open
`Erdos151.Order67.LowerDensity`. The cut and transfer proofs are complete.
The strict individual estimate still requires local link coverage. The
prescribed-path inequality is an independent input only where indicated.
No proof here assumes 33 highs, a completion of the original host, or a
signing hypothesis.

The checkout was `08d6ae0c445c50623651dec4d40955f84c3c9d5a`, 21 commits
after `6be97b7fe59748a78929ef85a2ca8cd6c7f404a1`. The lower33,
reduction, witness, exterior41 and integration sources agree between those
commits. The newer checkout includes the pathrank accounting and the
floor125 assignment used below.

## Interfaces

All graph variables have type `Reduction.Host`. Open `Reduction`,
`Exterior41` and `Lower33` for the following signatures. `Consumer.lean`
imports both public proofs and the independent historical audit and checks
these interfaces. Write A for `active G`, T for `supportSize G`, N for
`order Q`, F for `exc Q`, and e for `exc (J G)`. Here J induces all
ambient marked edges on A. Excess is twice the undirected edge count
minus eight times the support size, computed in Int. A crossing mark out
of A contributes to full excess E = e + m and is absent from e.

```lean
cutEight : K4Free G → Witness G Q → ∀ S : Set67,
  (∃ x, support Q x ∧ S x) → (∃ x, support Q x ∧ ¬ S x) →
  8 ≤ mass Q S (complement S)

omittedGain : K4Free G → WitnessCore.OrderFloor G 27 → supportSize G ≤ 37 →
  Witness G Q → (∃ v, active G v ∧ ¬ support Q v) → exc Q + 8 ≤ exc (J G)

support_eq : K4Free G → WitnessCore.OrderFloor G 27 → supportSize G ≤ 37 →
  Individual14 G → exc (J G) ≤ 20 → Witness G Q → support Q = active G

span : K4Free G → WitnessCore.OrderFloor G 27 → supportSize G ≤ 37 →
  Individual14 G → exc (J G) ≤ 20 → ∀ Q, Witness G Q → order Q = supportSize G

deleteActive : K4Free G → WitnessCore.OrderFloor G 27 → supportSize G ≤ 37 →
  Individual14 G → exc (J G) ≤ 20 →
  ∀ x, active G x → Colourable (inherited G (fun y => y ≠ x))

transfer : K4Free G → ¬ Colourable (marked G) → WitnessCore.OrderFloor G 27 →
  supportSize G ≤ 37 → Strict G → (supportSize G : Int) < 2 * exc (J G)

weakPrice : K4Free G → Cap G → Witness G Q → PriceTests Q →
  760 * (order Q : Int) ≤ 1524 * exc Q

square_bound : K4Free Q → Minimal Q → (∀ v, support Q v → degree Q v ≤ 9) →
  triangles Q = edges Q → 2 * (order Q : Int) ≤ 3 * exc Q

individual : K4Free G → Cap G → Witness G Q → PriceTests Q → order Q ≤ 37 →
  (order Q : Int) < 2 * exc Q

strict : K4Free G → Cap G → supportSize G ≤ 37 → LocalTests G → Strict G

atLeast18 : K4Free G → Cap G → ¬ Colourable (marked G) → 30 ≤ highCount G →
  WitnessCore.OrderFloor G 27 → LocalTests G → RankBound G → 18 ≤ exc (J G)

skipMiddle : K4Free G → Cap G → ¬ Colourable (marked G) → 30 ≤ highCount G →
  WitnessCore.OrderFloor G 27 → LocalTests G → RankBound G → exc (J G) ≤ 18 →
  supportSize G ≤ 28 ∨ 32 ≤ supportSize G

skipDirect : K4Free G → ¬ Colourable (marked G) → WitnessCore.OrderFloor G 27 →
  RankBound G → exc (J G) ≤ 18 → supportSize G ≤ 28 ∨ 32 ≤ supportSize G
```

`Individual14 G` means `∀ Q, Witness G Q → 14 ≤ exc Q`.
`Strict G` means `∀ Q, Witness G Q → (order Q : Int) < 2 * exc Q`,
the premise of `ComparisonFloors.liveGate`. `LocalTests G` means
`∀ Q, Witness G Q → PriceTests Q`. The grouped consumer is

```lean
original : K4Free G → Cap G → ¬ Colourable (marked G) → 30 ≤ highCount G →
  WitnessCore.OrderFloor G 27 → Tables → RankBound G →
  (supportSize G : Int) < 2 * exc (J G) ∧ 18 ≤ exc (J G) ∧
  (exc (J G) ≤ 20 → (∀ Q, Witness G Q → order Q = supportSize G) ∧
    (∀ x, active G x → Colourable (inherited G (fun y => y ≠ x)))) ∧
  (exc (J G) ≤ 18 → supportSize G ≤ 28 ∨ 32 ≤ supportSize G)
```

## Structural proof

* `Cut.lean` rebuilds `Critical.cut_eight` from `Order67G11CoreCut.lean`.
  Enumerate the crossing edges oriented from S. A conflict joins two
  crossing edges of a triangle. Three pairwise conflicts would give a K₄.
  With at most seven edges, `WitnessCore.split_of_le_seven` allows at most
  one monochromatic conflict. Flip the split if needed to avoid its
  internal colour. This joins two shore colourings supplied by minimality.
  It includes singleton shores. The specialised cut of at least eleven
  in `order67_lower/Order67StrictCut.md` requires two vertices on each
  side and additional cases. It is unnecessary here.
* `Transfer.lean` implements §1 of `order67_lower33/Order67Lower33.md`
  and the inherited-label convention in `order67_lower/LiveDeletion.md`.
  Choose R through an omitted active vertex. Its support meets that of Q
  since 27 + 27 > 37. At each Q vertex the R neighbours across the cut are
  disjoint from its Q neighbours and all are J neighbours. On the other
  side `Lower33.minJ` pays the eight per extra vertex. Thus e ≥ F + 8.
  This uses only subgraph inclusions. When Q spans, use `Lower33.exc_le`.
  Otherwise the gain covers T − N ≤ 10 in the strict inequality.
* At F ≥ 14 and e ≤ 20, every witness spans and every active deletion
  hits every witness. `deleteActive` uses the inherited restriction
  equivalence. At e = 22 the numerical choice F = 14 passes the gain test.
  With the additional rank and price inputs, `individual18`, `span24`
  and `delete24` work through e = 24. Their `LargeTests G` hypothesis
  asks for price tests only on witnesses with N ≥ 32 and F ≤ 16.
  `skipDirect` needs no prices at all. If T ≤ 31, the independent rank
  bound and parity imply F ≥ 18 for every witness and hence spanning.
* `liveGain`, `liveSpan`, `deleteLive`, `liveTransfer` and `liveWeak`
  work with a retained set Y of original vertices and at most 37 live
  vertices. They use an order floor of 24 on the **original** witnesses
  and the indicated original individual bounds. `Tables.live` supplies
  the strict transfer given this floor and the table hypotheses.
  No witness floor is applied to a newly marked deletion state.

## Unprescribed density and equality

The historical sources are §2 of `Order67Lower30.md`, `TenPrice.md`,
`TenPrice.py`, `TenLinks.cpp` and `MaxLink.cpp` in
`order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30`.
`Prices.lean` uses `Exterior41.triangle_rank` and `PathRank.ten_cancel`
with the empty prescribed set. Its exact signed identity is

```lean
total (slack Q) + 312 * (triangles Q - edges Q) =
  1524 * exc Q - 760 * (order Q : Int)
```

Slack at a supported v is 488 + 1680(d − 8) minus the signed score
defined in `Prices.lean`. `PriceTests Q` is precisely
`PathRank.NineLocal Q (fun _ => False) ∧ TenTest Q`. The second part
requires score < 3776 at degree ten with at most four heavy neighbours.
With five or more, `manyHeavy` gives score ≤ 3595 using Mantel. For d ≥ 11
the bound of 484 per spoke suffices. Hence slack is nonnegative and
exceeds 72 at every degree ≥ 10. The estimates use the ambient degree
cap and the individual Q for all labels. `ofRaw` also accepts Lean 23's
unfiltered `RawCover` with empty prescribed set plus `TenTest`.

Through order 37 the weak inequality leaves only equality to exclude.
If N = 2F, even F gives N ≤ 36. The budget is 2N ≤ 72, forcing
triangles = edges, exactly F eights and F nines (`priceEquality`).
A floor of 27 alone still permits the arithmetic value 28.

The new proof in `Arrows`, `Orientation`, `Ring`, `TwoStars`, `FeedDefs`,
`Feed`, `Shade`, `Double` and `Count` develops the assignment argument of
`order67_unified_interval/active_contacts/Rank.md`. It uses the existing
assignment and no-alternation results. In the square case each edge
selects a triangle. Its third vertex defines a successor at each endpoint.
Choose one minimal closed cycle per star. Each has at least five positions
since short even cycles give alternating signs and triangles give K₄.

For an edge on both selected cycles, follow the opposite predecessor
at each end. A positive sign in a backward colouring gives a forbidden
two-star signing by flipping the other side. Negative signs on both
predecessor trees give one with the shared edge unsigned. Thus one side
has a position feeding the cycle outside that tree. Two disjoint cycles
would require degree ten. First entry in one or three steps gives a
positive sign, and two steps give K₄. At least four off-cycle positions
are needed. These sets are disjoint for different first entries, so at
most d − 8 cycle positions are charged per star. Removing them leaves
at least 5N − F incidences using each edge at most once. Consequently
2N ≤ 3F by `square_bound`, contradicting N = 2F > 0. This last theorem
has **no** price, catalogue, rank-bound or order-floor parameter.
`Density.lean` therefore excludes equality uniformly, including 24, 28,
32 and 36, once the local prices establish the equality conditions.

## Finite checks and remaining obligations

`Lookup`, `PriceCheck`, `SmallCheck`, `SmallData`, `PriceRows0` through
`PriceRows3`, `PriceData`, `PriceTen` and `Links` separate the finite
score checks from their graph hypotheses. A clause requires at least
one listed neighbour to have degree ≥ 9 in Q.

| d | listed links | clauses | proved by degree | other clauses |
|---|---:|---:|---:|---|
| 8 | 7 | 65 | 6 | 30 diamond, 25 triangle, 4 sieve |
| 9 | 61 | 206 | 4 | 85 endpoint, 61 triangle, 56 sieve |
| 10 | 882 | 204 | 20 | 171 pairs, 11 triples, one size 8, one size 10 |

The kernel checks all 33,024 masks on the listed small matrices, using
exact costs or an upper bound certified on a submask. The latter bounds
every extension even when the exact cost is nonmonotone. At ten,
`Ten.branch_sound` covers every mask hitting the clauses by branching on
a required heavy position. `Ten.numberBase` proves the triangle, degree
and split hypotheses on actual links and transports a relabelling to a
frame. The graph proofs construct the actual heavy mask and use
`R13.light_codegree` and `R13.Strong.codegree` for the degree clauses.

The following four fields of `Tables` remain open.

1. `Small.Census` must relabel each triangle-free graph on Fin 8 or Fin 9
   with minimum degree two, maximum degree at most n − 4 and no one-exception
   split to a listed matrix. The first gap is completeness at Fin 8.
2. `Ten.Census` requires the analogous classification on Fin 10.
3. `∀ Q, K4Free Q → Minimal Q → Small.Screens Q` must prove the remaining
   261 clauses. The first case is mask 70 on `Small.link0` with rows
   `[216,224,224,33,33,30,7,7]`. Positions 1, 2 and 6 cannot all be light
   by the required light-diamond exclusion. Masks 1 and 32 already follow
   by degree. The other families require the endpoint, triangle and
   anchored pair recolouring tests.
4. `∀ Q, K4Free Q → Minimal Q → Ten.Screens Q` must prove the 184
   nonsingleton clauses, including the remaining pair recolouring cases.

The two censuses require an exhaustive relabelling proof or a checked
generation certificate. The two screens require graph-level restoration
and its translation to the specified row masks. `Tables.tests` and
`Tables.localTests` give the reduction. Proving just `LocalTests G` for
the relevant witnesses also suffices. Neither the Python outputs nor
the C++ enumeration discharge these graph obligations.

`ResidualTests`, `ResidualData` and `Residual` give an independent audit
of the historical equality records. `audit32`, `audit36` and `distinct`
check six and nine distinct balanced pairs, labels, triangle congruences,
slack totals and rejection. `Residual.sound` and `exclude` prove that no
graph represents a listed pair, using distinct neighbours of type (3,0),
a third nine required by a (4,2) incidence, and the four common nines
required by a mixed (4,4) incidence. Historical multiset enumeration is
replayed externally. The strict proof uses `square_bound` independently
of that enumeration.

For the original host the other inputs are the separate `Lower33.RankBound G`
and `WitnessCore.OrderFloor G 27` from `Exterior41.original_floor30`.
The latter takes qualifying completed-host data with the four fields
`privateGroups`, `failure`, `survival` and `prices`. The branch contains
the Round 13 price result. The first three graph-level obligations remain
external here. The immediate consumers are the 30–32 lower price systems,
`ComparisonFloors.liveGate` and the H32 selection proof using `deleteActive`.

## Reproduce

Run from the repository root with Python 3.10+, a C++ compiler and the
pinned Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

```sh
python3 -B order67_lean/lowerdensity/check.py
```

The driver verifies 74 SHA-256 pins in `inputs.sha256` after LF
normalisation. It runs `SmallExtract.py`, `PriceExtract.py` and
`residual.py` in comparison mode and replays the upstream TenPrice
script with assertions. The historical small counts are 93 → 6 → 0
and 7,654 → 305 → 4 → 0. At ten they are 914 → 158 → 0. The paired
totals at 24, 28, 32 and 36 are respectively 0, 0, 6 and 9.

Lean runs serially with `-j1 -s65536 -DElab.async=false -DwarningAsError=true`
and a fresh temporary module path. A killed process may be retried up to six times.
Each successful module must pass its printed axiom audit. The consumer
checks 50 named declarations against the allowlist `propext`,
`Classical.choice` and `Quot.sound`. Its negative tests include removing
the first link's clauses, the weak point N = 32, F = 16 with slack 64,
and the e = 22 boundary. All finite Lean checks use kernel reduction.
