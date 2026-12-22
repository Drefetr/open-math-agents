# Order 27 exterior histogram and singleton

Import `order67_lean.histogram27.Histogram` and open
`Erdos151.Order67.Weighted27`. The weighted census, Ramsey bounds,
comparison argument and ambient singleton test are proved in Lean.
**Two finite small-region premises remain open in Lean.** The exported
theorem is conditional on exactly those premises.

```lean
example {G : Host} (caps : RegionCaps G) : Histogram27 G :=
  histogram27 caps

example {G : Host} {S : Set67} (caps : RegionCaps G)
    (hall : Hall27 G) (h : Local27 G S) : edges (inherited G S) ≤ 124 :=
  ceiling caps hall h
```

The examples also open `Reduction` and `Exterior41` under `Erdos151.Order67`.
[Consumer.lean](Consumer.lean) imports the result and checks the full
expansion of the public type. The direct consumer is
[Exterior41.induced124](../exterior41/Exterior41.lean). Pass
`histogram27 caps` as its last argument, or as the final field in the
`inputs` conjunction of [Threshold.combine](../integration/Integration06.lean)
on the same completed host. There is no dependence on Floor125, Hall27
or the high count in the histogram proof itself. No upper bound or
critical witness is required to select the 27-set.

## The two remaining finite theorems

[Regions.lean](Regions.lean) defines `SafeCap G D k` to mean that every
subset of D safe in G has size at most k. The bare graph `barePart G D`
keeps the original bare labels on D and isolates everywhere else.
`barePart_twice` proves that the ordered count is twice its edge count.
`atMostTwo` passes the bound to every subregion.

| Field of `RegionCaps G` | Required statement for a K₄-free G | External source |
| --- | --- | --- |
| `rigidity18` | Every bare-free 18-set of safe cap eight has minimum induced degree at least seven. | [Caps, additional rigidity at order 18](../../order67_unified_interval/pure_neighbourhoods/five/Caps.md#additional-rigidity-at-order-18), including `solve18` |
| `twoBare15` | No 15-set with at most two ambient bare edges has safe cap seven. | [TwoBare](../../order67_unified_interval/active_contacts/round3/TwoBare.md), including the one-vertex extension test in Caps |

To finish the unconditional field, prove these two statements and form
`histogram27 ⟨rigidity18, twoBare15⟩`. A proof by enumeration would need
coverage of actual graphs, including saturation, isomorphism reduction
and the deletions allowed when extending a parent. The C++ replays
below give independent numerical checks only.

For the first application, `Region.twenty` shortens the argument in
[I27](../../order67_unified_interval/by_high/H39/I27.md). Inside a putative
20-set Z of cap eight, deleting two vertices covering all bare edges
gives a bare-free 18-set. No surviving vertex can be adjacent to both
deleted vertices, since its degree would drop from at most eight to at
most six. The deletion argument also rules out a single vertex covering
the bare edges and the bare-free case. With two disjoint bare edges xy
and zw, the three neighbourhoods of x, y and z in Z are pairwise
disjoint. Bareness gives the first disjointness and the two possible
cover deletions give the others. Each has at least seven positions,
impossible on 20. This avoids both the order-19 search and the general
two-extra-vertices search. The second field directly bounds the cap-seven
region by 14.

For a safe exterior set T the missed region inside S has cap
13 − |T| by `missedCap`. Counting each reached vertex once bounds the
number reached by the total ambient contact mass in `missedMass`.
Consequently `floors` gives 8 for every five and 13 for every six.

## Checked comparison and recursion

* [Ramsey.lean](Ramsey.lean) proves the six bounds 1, 3, 6, 9, 14, 18 on
  triangle-free induced subgraphs. At 18, a degree sum argument forces
  regular degree five and exact counts in the nonneighbourhoods. For each
  x, the set B(x) of nonneighbours with one common neighbour has size
  four. Along an edge xy the intersection size is 4 − 3|B(x) ∩ N(y)|.
  This forces a neighbour with the same B-set at every vertex and an
  edge with a singleton intersection, which are incompatible by symmetry.
  The proof requires no imported Ramsey table.
* `light_counts` uses the two floors on independent sets in the fixed
  comparison to bound the numbers at weights ≤1 and ≤2 by 13 and 17.
  [Clipping.lean](Clipping.lean) charges at least four for every omitted
  position. The restriction `Light` has the original weights. No floor
  is asserted on a set of artificially decreased weights.
* [Starts.lean](Starts.lean) proves membership, uniqueness and length
  **6,575** of the initial list. For p = (a,b,c,d) the omitted count is
  40 − |p| and the clipped cost bound is equivalent to
  4a + 3b + 2c + d ≥ 59. There are no assumptions about the identity
  of a vertex in a particular weight class.
* `Valid F P k s w` requires the two floors and size cap for every
  independent subset of P after adding the size s and weight w of the
  fixed set. This invariant is true initially by `comparison_ok`.
  `valid_rest` adds a root and deletes it and its neighbours. The actual
  neighbour row is independent in F. `allowed` realizes cheapest prefixes
  of that row and `expensive` bounds a Ramsey subset in a population.
  `terminal` checks the fixed set itself, including at s = 6.
* [Replay.lean](Replay.lean) gives a separate semantic proof for
  [Weight27.cpp](../../order67_unified_interval/by_high/H39/Weight27.cpp).
  `replay_comparison` uses `initial` and `replay_ok` to prove preservation to **every depth**, including the
  restriction without threes. Both recursive calls strictly reduce
  population size. The checks include 13 − s and 13 − i, nonnegative
  residuals, a row at every occupied weight, the two Ramsey prefix
  bounds and every mask. The cut implications quantify over all row
  bounds, hence also the minima and maxima on the available rows.
  `internal` uses [Mantel](Mantel.lean), and `crossing` counts the same
  crossing edges in the two directions. `degree_ok` supplies the degree
  condition with the original weights. `option_super` preserves the
  ambient row and recursively checks the restricted comparison.
* `weighted` forces the population (0,2,15,23), hence all 40 positions
  are present and the weight is 101. For **each** weight-one vertex,
  `ambient` applies `visit_super` to its actual exterior neighbourhood.
  All subsets of that neighbourhood are safe by K₄-freeness and their
  common neighbour. The remaining vertices avoid the root even in G.
  There is no comparison cut on the ambient row. The row (0,1,4,0) gives
  five exterior neighbours of total weight nine. `exterior_row` selects
  one such vertex. Only the subsequent consumer `ceiling` invokes
  `induced124`, where the diameter bound would force 9 ≥ 13 + 5.

## Kernel certificate

[Extract.py](Extract.py) pins Weight27.cpp at SHA-256
`9ae060c7623e1cca915f18ca80fdb3d9cf7c1c3317287ffc88c812131f5421a2`.
It uses a temporary C++ library to find hints, dropping the bound 13 − i
in this search. [Weaken.lean](Weaken.lean) and `Real.weaken` prove that
one may select a smaller population and increase its weights through
three, precisely under the four cumulative count bounds. Raising a
weight may invalidate 13 − i, hence its omission from this certificate.
The cap 13 − s survives. This permits a short list of exclusions to cover
many residuals.

[Check.lean](Check.lean) requires a proof field for every rejected
population. `box_ok` covers each row within the remaining populations
and the size budget. Every row either supplies the desired bound, fails
a prefix or leaves a residual covering a previously proved exclusion.
An impossible lower bound of 41 in one class represents absence of any
row. This is checked by the same internal inequality. The 215 entries
in [Census.lean](Census.lean) consist of 35 Ramsey tests, 151 internal
tests (including absent rows) and 29 crossing tests. Lean checks the
arithmetic by kernel reduction. No generator claim is a premise.

The outer list has 61 entries. For every triple (a,b,c), `cover_ok`
checks the smallest d satisfying the cost bound. Each larger d covers
the same excluded population. At the exceptional triple only d = 23
fits. `exact_census` and `exact_singleton` are equivalences for the
compact tests, including the positive direction. `census` and
`singleton` are one-way implications for actual populations and rows.
Survival does not assert existence of a comparison graph.

## Reproduce from the repository root

Use Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` on PATH
or set LEAN to its executable. Use Python 3.10+ and GNU C++17.

```sh
python3 -B order67_lean/histogram27/check.py --replay
```

The driver regenerates the certificate in memory and compares every
byte. Only an explicit `python3 -B order67_lean/histogram27/Extract.py --write`
rewrites the generated file. The driver builds the consumer's Init-only
dependencies serially into a fresh temporary tree. Warnings are errors.
Asynchronous elaboration is disabled to bound peak memory. The broad
build is unnecessary. Omit `--replay` to skip the external calculations.

## Verification record

The isolated sparse checkout started at the comparison commit
`02424758be60e12bb98985a76fb1b838c0d8c092` on
`Drefetr/open-math-agents`, branch `research/order67-ten-high`.
The incremental bundle passed the manuscript SHA-256 and prerequisite
checks, and a private Git store recovered
`1a9cb153674c52b2dcffd1f548fa3be8e15a7915`. The blob IDs of the two
Weighted sources, both TwoBare sources, both Caps sources and
Nineteen.md match the live tree. No historical proof file is imported.

The generated Census.lean has SHA-256
`ea8c1cce674f46229560a4aed1d377bbde5ac8c7d7c9b5af19fce4a4449fecb8`.
The other replay hashes are in [check.py](check.py). Assertions were
enabled throughout. Timings include compilation where applicable.

| Test | Observed result | Seconds |
| --- | --- | ---: |
| Extract.py | Byte-identical generation, 215 proof entries | 1.68 |
| I27.py | 101,373 ordinary Hall checks plus the two-bare case, 6,575 starts, same survivor and singleton row on both runs | 4.12 |
| Caps.cpp | 215 residual visits, 270 independent sets, 682 single rows, zero compatible pairs at order 18 | 4.04 |
| TwoBare.cpp | 1,316 saturated parents, 16,304 candidates, 11 double replacements, zero passing degree | 7.24 |
| Fresh serial Lean build | 52 modules, 50 transitive axiom reports, warnings treated as errors | 118.82 |
| Census.lean alone, included above | All kernel tests passed | 49.04 |

Only `propext`, `Classical.choice` and `Quot.sound` occur in the axiom
reports. [Boundary.lean](Boundary.lean) verifies a genuine triangle whose
two-colour comparison loses an ambient neighbour, rejects an underweight
six and checks that removing the first outer exclusion leaves the
additional population (0,3,13,24). Starts.lean also detects a missing
branch and a one-unit change to an interior histogram.

The new C++ run has no reverse matching. The second run in I27.py
specialises the older [Weighted.cpp](../../order67_unified_interval/active_contacts/round3/Weighted.cpp)
to 40 positions with the same two floors, keeps reverse matching and
disables its old zero-bare equality rule. Neither run is invoked by a
Lean proof. The replays do not prove correctness of the implementations
or settle either small-region input.
