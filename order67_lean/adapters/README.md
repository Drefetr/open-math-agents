# Signing and completion on SimpleGraph

Import `order67_lean.adapters.Host`. Open `Erdos151.Order67.Adapters`.
The public theorem packages the guarantees about one fixed output in a
proposition with named fields.

```lean
theorem reduce67 (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4) (cap : Cap G)
    (bad : ¬ Colourable (Marks G)) :
    ∃ H : SimpleGraph (Fin 67), Reduced G H
```

For `r : Reduced G H`, the following facts hold together on the original labels.

| Fields of r | Guarantee |
| --- | --- |
| `free`, `cap`, `bad` | H is K₄-free, every safe finset has size at most 13 and its marked graph is noncolourable. |
| `bare`, `bareDegree_le`, `high`, `highCount_le` | All old bare edges persist. Each bare degree can only increase, every old high stays high and h₀ ≤ h. |
| `marks_le`, `safe` | The new marked graph is a subgraph of the original. Every H-safe finset was G-safe. |
| `witness` | For **each** spanning Q, `Witness H Q ↔ Witness G Q`. Isolates are allowed. |
| `stable`, `diameter`, `degree` | H admits no partial signing in the stated convention. Every distinct nonadjacent pair has a common neighbour and every degree lies in 6–13. |
| `stages` | A SimpleGraph J reached by trimming, with no signing, from which H is reached by filling gaps. The path predicates use `ofSimple`. |

The proof calls `Reduction.reduce67` once. `Reduced.accounting` also gives
equality of the critical union, active predicate, support size, critical
excess and potential in the relation model. Induced excess and debt can
decrease. Bare excess can increase. There is no transfer of a lower bound
from h to h₀.

## Interfaces

* [Basic.lean](Basic.lean) depends only on Mathlib's graph finiteness module
  and the [published relation layer](../reduction/README.md).
  `ofSimple`, `toSimple`, `toSimple_ofSimple`, `ofSimple_toSimple`, `sub_iff`
  and `le_iff` work for any vertex type in Type. For Fin n,
  `predOf`, `collect`, `mem_collect`, `predOf_collect` and `collect_predOf`
  convert in both directions. `count_eq_card` applies `Reduction.count_eq_length`
  to the nodup list of a finset. Use `count_predOf`, `card_collect` and
  `degree_eq` for the special cases.
* [Graph.lean](Graph.lean) imports [Order67BareEdges](../../Order67BareEdges.lean).
  Use `bare_iff`, `bareDegree_eq`, `high_iff` and `highCount_eq` at the
  inclusive threshold six. `k4free_iff` uses `SimpleGraph.IsNClique 4`.
  `safe_iff`, `safe_collect_iff`, `cap_iff` and `cap_iff_no_fourteen`
  connect the two presentations of safety and both cap formulations.
  `complete_iff` and `noSigning_iff` translate the diameter and signing
  quantifiers. A signing may have values off the edge set and positive
  values on bare edges. Symmetry is global, negative bare edges are
  forbidden, and every triangle has both signs or neither.
* [Host.lean](Host.lean) imports [ResidualComparison](../../ResidualComparison.lean)
  and through it [RootedSpokeExtension](../../RootedSpokeExtension.lean).
  `Marks G` abbreviates `Residual.nonbareGraph G (Function.Embedding.refl _)`.
  `marked_eq` and `inherited_eq` identify the relation graph and any embedded
  restriction. The latter takes the marks **before** restricting. In
  `ambientBare_iff` symmetry turns the common neighbour's two outgoing
  edges into two incoming edges. `good_iff` and `colourable_iff` keep the
  same total colour function, since both definitions require global
  symmetry. `marked_colourable_iff` also changes the graph presentation.
  `degree_split` gives marked degree plus bare degree equals host degree.
* `proper_iff_card` and `pairs_lt_iff_card` in Basic require J ≤ Q.
  Strict subgraph inclusion, strict decrease in unordered edge count
  and strict decrease in ordered pair count are equivalent **under
  inclusion**. `minimal_iff` uses the unordered test on every spanning
  subgraph. `witness_iff` and `noncolourable_iff_witness` in Host use
  this minimality without any positive degree or order assumption.

## Next consumers

**Lean 06.** `comparison G good keep` supplies a triangle-free SimpleGraph
and proves that all its independent finsets satisfy `SafeOn G`. It uses
`safe_iff_ambientSafe` with the identity embedding. Apply attainment of
the upstream H to this comparison. Under H 67 = 14, a cap then rules out
`good`, supplying exactly the last input of `reduce67`. The complement
step uses `exists_safe_iff_transversal_le` at k = 14 in the historical
[Order67Reduction](../../Order67Reduction.lean) environment.

**Witness and exterior proofs.** Apply `(witness_iff G Q).mpr` and
`(k4free_iff G).mpr`, `(cap_iff G).mpr` to use the relation lemmas.
For an exterior embedding use `inherited_eq` and `good_iff`. The adapter
uses no witness order floor, numerical exclusion, graph coverage,
colourability consequence of the cap, Ramsey statement or high-count
theorem. These inputs remain separate obligations for the full threshold result.

## Focused reproduction

From the repository root with Python 3, set `LEAN` to the Lean 4.33.1
executable (or put it on PATH). Set `LEAN_PATH` to the pinned prebuilt
Mathlib and dependent library directories, separated by the OS path
separator. With an existing pinned Formal Conjectures checkout at
`$FORMAL`, one Bash invocation is

```bash
LEAN_PATH="$(find "$FORMAL/.lake/packages" -type d -path '*/.lake/build/lib/lean' | paste -sd:)" \
  python3 -B order67_lean/adapters/check.py
```

[check.py](check.py) checks the compiler commit and the recorded manifest
pins, resolves the five direct Mathlib imports and builds in a fresh
temporary directory. It compiles twelve relation modules, the three
historical modules above and Basic, Graph and Host. No Lake build or
high-count chain runs. The caller supplies the pinned binary dependencies.
A separate Lean process checks [Consumer.lean](Consumer.lean), including
empty and full sets at every n, a three-vertex triangle restricted to
two vertices, deletion of one unordered edge in both orientations, and
failure of strict comparison at equality. The driver rejects missing,
reordered or additional axiom reports and any axiom outside `propext`,
`Classical.choice` and `Quot.sound`.

### Historical import boundary

The full `Order67Reduction` import leads through four OMAReductions files
to the umbrella `Mathlib` and `FormalConjectures.ErdosProblems.«151»`.
Those objects and hence `Order67LinkTrimming` and `Order67NormalForm`
were unavailable in the focused environment. The following are the
remaining checks against **compiled historical names**.

| Adapter | Historical source |
| --- | --- |
| `SafeOn`, `highCountOn` | `Safe`, `highCount` in Order67Reduction |
| `Diameter` | `DiameterTwo` in Order67NormalForm |
| `NoSigning` | Signing clause in `exists_bare_maximal_counterexample_normal_form` using `triangleHasColor` from Order67LinkTrimming |

By default the driver verifies the LF-normalized hashes of those three
files, extracts exactly four definitions into a separate `SourceCheck`
namespace and checks [Project.lean.in](Project.lean.in) against them. The
probe tests definitional equality and applies the host theorem with those
formulas. It defines no historical names in the public modules. To check
the actual names, add the existing object roots for Order67NormalForm and
its transitive dependencies to LEAN_PATH and append `--project` to the
same command. This mode substitutes the real import for the source
extracts. It will fail if the object is missing.

## Verification record

The comparison was `e7c4798da4f158a6c5b6b55aa72b9a7f86573c89`. The checkout
started at `eedfba756acb5a3a456ab20371acb92c81184b0b` with the audit.
The subsequent `772cc27e5a112d4aeb9a444b081f01e233893834` added the witness
package independently. No adapter depends on that package.

Lean 4.33.1 Linux revision `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
The nine package revisions in Formal Conjectures
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` matched the build manifest,
including Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The focused
cache contained 973 Mathlib and dependency modules. The full historical
`--project` import was not run.

The first two modules were published at
`d488ce7259060ac793b9e523dd69cfae09c2cc34` with the same two blob IDs
as local commit `b44a23c3fc8410071d8a273b96cfb66641ecdb6d`.
The intervening H38 and H34 commits touched independent directories.
Host and its consumer were tested on that published baseline.

The Linux check used the individual focused compiler invocations
(`lean -j1 -s65536 -DwarningAsError=true --root=… -o …`) in a private
output directory and the driver's separate diagnostic and report checks.
The times below are wall seconds for individual processes on a memory-constrained
machine. They include import time and vary substantially with filesystem load.

| Process | Seconds |
| --- | ---: |
| Basic | 100.249 |
| Order67BareEdges | 65.503 |
| Graph | 256.687 |
| RootedSpokeExtension | 201.939 |
| ResidualComparison | 814.370 |
| Host | 108.648 |
| Independent diagnostics | 328.744 |

The four tests and all **51** transitive reports passed. Thirteen reports
used no axioms, five used `propext` and `Quot.sound`, and 33 used those
two and `Classical.choice`. The last group includes `reduce67`,
`Reduced.accounting`, `comparison` and the isolated `SourceCheck.host`.
The first diagnostic run exposed an incorrect type inference in the
test embedding. The corrected run uses the explicit codomain Fin 3.
The final review through `5540f646e3925903b28acf4e487bf203ddb9c57a`
found no change to any input from the partition or exterior commits.
