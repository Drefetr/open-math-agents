# Colourable comparison and the order-67 threshold

Import `order67_lean.threshold.Threshold` and open
`Erdos151.Order67.Threshold`. The endpoint is **conditional**. The outstanding
graph theorem is `NoObstruction` in [Residual.lean](Residual.lean).

```lean
theorem threshold67 (exclude : NoObstruction) (hH : Erdos151.H 67 = 14)
    (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ 67 - Erdos151.H 67
```

[Threshold.lean](Threshold.lean) also exports `safe_fourteen` and
`transversal_le_53`. Both take `NoObstruction`, `14 ≤ Erdos151.H 67` and
K₄-freeness. Equality is used to identify 53 with the upstream bound.
Neither the Ramsey lower bound nor an all-orders conclusion is proved here.

## Proof and public interface

* [Comparison.lean](Comparison.lean) uses `RootedColoring.GoodEdgeColoring`
  from [RootedSpokeExtension.lean](../../RootedSpokeExtension.lean).
  `Marks G f M` says that the edges of M are exactly the adjacent pairs
  whose images under f are nonbare in G. At f = id this is the adjacency
  of `markedGraph (labelOriginal G)`. The abbreviation `Colourable G` is
  exactly `Adapters.Colourable (Adapters.Marks G)`. The lemma
  `inherited_marks` supplies the label condition for every embedding.
  The comparison has no degree or high-count hypotheses.
* `kept` retains an ambient bare pair or a marked edge of colour b. Its
  symmetry proof needs symmetry only on marked edges. The project goodness
  predicate supplies symmetry on all pairs. `triangle_mark` sees the third
  vertex of any triangle, so `kept_triangle_free` rules out a retained
  triangle by the split condition. In `kept_safe` an independent finset
  avoids bare pairs and any triangle would be entirely of colour !b.
  Safety applies to the image finset even if a marked pair loses all
  common neighbours inside the restriction. `compare` specialises to id.
  `kept_eq` proves agreement with the existing `Residual.comparisonGraph`
  for total symmetric colourings.
* [Attainment.lean](Attainment.lean) uses the natural supremum in the
  [pinned definition](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/151.lean).
  `zero_mem_sizes` uses the empty finset. `sizes_le` tests the universal
  property on the edgeless graph and bounds the witness by n.
  `H_mem_sizes` applies `Nat.sSup_mem` with both proofs. `attainH` gives
  `∃ S, G.IsNIndepSet (Erdos151.H n) S` in every triangle-free G on
  `Fin n`, including n = 0. No conjecture statement is used.
* `safe_of_colourable` gives a safe finset of **exactly** H n vertices.
  `safe_fourteen_of_colourable` uses the lower bound and keeps the entire
  witness. `not_colourable_of_cap` gives the contradiction with `Capped`.
  `safe_fourteen_of_exclusion` takes the project-only contradiction.
  The forward direction of [exists_safe_iff_transversal_le](../../Order67Reduction.lean)
  at k = 14 supplies the transversal bound.
* `close_of_noObstruction` uses the published [Lean 05 graph adapters](../adapters/Graph.lean).
  The project predicate Safe agrees with `Adapters.SafeOn` by definition.
  `Adapters.cap_iff_no_fourteen`, `Adapters.k4free_iff` and `Adapters.cap_iff`
  supply the graph and cap inputs. [Adapters.marked_colourable_iff](../adapters/Host.lean)
  supplies the colouring equivalence with the same colour function.
  All output reasoning stays in Lean 03's relation API.

## Next consumer

The graph exclusion client can import just `order67_lean.threshold.Residual`.
Prove `NoObstruction` by introducing G, F, original K₄-freeness, cap,
noncolourability and `Output G F`. The latter is the entire conjunction
from [reduce67](../reduction/Host.lean), including the stages, labelled
witness equivalence, safety pullback, no signing, completion, degree range
6–13, bare inclusion and h₀ ≤ h. An original lower bound may be applied to G
and transported to F. A proof ruling out every reduced F with the stated
properties also suffices. No high-count interval, graph coverage, finite
catalogue or arithmetic exclusion is implicit in this package.

Apply `threshold67 exclude hH G h4` after proving that one exclusion.
[Consumer.lean](Consumer.lean) checks the exact types and prints both
definitions. [Axioms.lean](Axioms.lean) reports transitive dependencies
separately. [Tests.lean](Tests.lean) exercises order zero, an isolated
vertex, a bare edge with asymmetric off-mark values, a split triangle,
a monochromatic failure and a restriction missing its triangle witness.

## Focused reproduction

From the repository root set `LEAN` to the absolute Lean 4.33.1 executable,
`FORMAL` to Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
and `MATHLIB` to Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`.
Use the corresponding prebuilt Mathlib cache and package objects. The needed
roots are `Mathlib.Combinatorics.SimpleGraph.Clique`, `Mathlib.Data.ENat.Lattice`,
`Mathlib.Order.CompletePartialOrder`, `Mathlib.Tactic.Push`, `Mathlib.Data.Fintype.Card`
and their imports, including `SimpleGraph.Finite` and `SimpleGraph.DeleteEdges`.
The driver discovers the Lake package libraries under the supplied roots.

```bash
python3 -B order67_lean/threshold/check.py --formal "$FORMAL" --mathlib "$MATHLIB"
```

The driver checks the Lean release and commit, the pinned Lake revisions,
source hashes and the archive/member hashes in the [build manifest](../build/dependency_manifest.json).
It builds in a fresh temporary directory with its own LEAN_PATH.
All 12 required Lean 03 modules and all three Lean 05 modules are compiled
from source. Every threshold source is compiled unchanged, with warnings
treated as errors. No objects or source edits go into the repository.

**Scope of the checked imports.** This machine lacked the prebuilt
Formal Conjectures umbrella and historical reduction objects. The driver
compiles the pinned FormalConjecturesForMathlib clique file verbatim. It
uses the exact `Erdos151.H` declaration from the pinned 151 source and the
five complete pivot proofs in lines 300–498 of the archive's R3 member.
These are compiled as `PinnedInputs`. In a temporary copy of
`Order67Reduction.lean`, only the first import is replaced by that module.
The complete proofs of `safe_iff_transversal_compl` and
`exists_safe_iff_transversal_le` are checked. The source of H has Git blob
`e0214b7beb175306b23c97552c2579c44ba9a834`. The consumer also checks its
defining equation by reflexivity. The open conjecture declarations are
excluded. The pivot source produces unused-variable warnings.

Where the full historical objects are already available, set `LEAN_PATH`
to the matching project, Formal Conjectures and Mathlib libraries and run
`python3 -B order67_lean/threshold/check.py --project`. This mode requires
prebuilt `Order67Reduction`, `Order67BareEdges`, `RootedSpokeExtension` and
`ResidualComparison` with their imports. It bypasses source extraction.
That full-import mode was unavailable here. The broad audit and 25-high
build stayed paused.

## Verification record

The isolated sparse checkout started at
`eedfba756acb5a3a456ab20371acb92c81184b0b`, the audit commit after comparison
`e7c4798da4f158a6c5b6b55aa72b9a7f86573c89`. The integrated run used
`241ca3dbd4b97fff6e1146269e25a1a84d956f8f` including the published graph and
colouring adapters. No intervening numerical exclusion is used.

On Linux, Lean 4.33.1 commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`
with cached external dependencies took **44.080 s** in a clean output
directory. Residual took 0.597 s, Attainment 2.184 s, Comparison 2.647 s,
Threshold 2.210 s, Tests 2.465 s, Consumer 2.742 s and Axioms 2.117 s.
All **34** transitive reports passed. The definitions or proofs of
`kept`, `triangle_mark` and `kept_sub` use no axioms. All other reported
sets are contained in `{propext, Classical.choice, Quot.sound}`. The
runner fails on a missing or additional report or any other axiom.
