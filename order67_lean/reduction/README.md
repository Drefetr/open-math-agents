# Signing and completion on the original vertices

**Checked endpoint** — `Erdos151.Order67.Reduction.reduce67` in [Host.lean](Host.lean).
The proof runs with Lean 4.33.1 and `Init`. It takes a symmetric loopless
relation on `Fin 67`, K₄-freeness, the safe cap and failure of good colouring
of the ambient marked graph. It returns the completed host on those same
vertices. [Consumer.lean](Consumer.lean) restates the full type and separately
uses the result to transfer the critical quantities.

**Integration boundary** — This package uses its own `Graph` and predicate
subsets. The statements in [Presentation.lean](Presentation.lean) and
[NormalForm.lean](NormalForm.lean) are checked. Instantiation with Mathlib
`SimpleGraph`, `Finset` and the project's declarations remains open. The
adapter list below specifies that boundary. No threshold, colourable-case
theorem, numerical exclusions, enumeration or rank hypothesis enters the proof.

## Public interface for Lean 02

Use the namespace `Erdos151.Order67.Reduction` throughout. Import
`order67_lean.reduction.Host` for the graph result. The stronger accounting
client also imports `order67_lean.reduction.Invariants`. Import
`order67_lean.reduction.NormalForm` for the source-facing equivalences.

```lean
theorem reduce67 (G : Graph (Fin 67)) (h4 : K4Free G) (cap : Cap G)
    (bad : ¬ Colourable (marked G)) :
    ∃ H, K4Free H ∧ Cap H ∧ ¬ Colourable (marked H) ∧
      (∀ ⦃x y⦄, Bare G x y → Bare H x y) ∧
      (∀ v, bareDegree G v ≤ bareDegree H v) ∧
      (∀ v, 6 ≤ bareDegree G v → 6 ≤ bareDegree H v) ∧
      highCount G ≤ highCount H ∧
      Sub (marked H) (marked G) ∧ (∀ S, Safe H S → Safe G S) ∧
      (∀ Q, Witness H Q ↔ Witness G Q) ∧
      NoSigning H ∧ Complete H ∧ (∀ v, 6 ≤ degree H v ∧ degree H v ≤ 13) ∧
      ∃ J, TrimTo G J ∧ NoSigning J ∧ FillTo J H
```

Here `H` denotes a graph. The high counts are h₀ = `highCount G` and
h = `highCount H`. Neither count is the upstream function on orders.
`reduce` supplies the dimension-independent part on every `Fin n`.
`Complete` means that distinct nonadjacent vertices have a common neighbour.
The final conjunct gives actual finite sequences of the two allowed moves.

### Witness and signing semantics

* `Witness G Q` means `Sub Q (marked G) ∧ Minimal Q`. The graph Q is spanning,
  may have isolated vertices, is noncolourable, and every proper spanning
  subgraph is colourable. `minimal_iff` equivalently tests strict decrease
  in ordered edge count under inclusion. `exists_minimal` and
  `noncolourable_iff_witness` use finite minimisation.
* An `Admissible B s` assigns `some false` or `some true` symmetrically to a
  nonempty subset of B edges. All other pairs have value `none`. Every
  B triangle either has both signs or has neither. We take B = `marked G`
  at a host. In `extend_good` only symmetry and mixing on Q are required.
  An unsigned proper subgraph of a minimal Q would have a colouring, so
  `Minimal.avoids` gives `s x y = none` on **every** Q edge.
* `Good.restore_edge` extends a colouring across any edge with at most one
  common neighbour by avoiding the colour of one incident spoke if needed.
  `Minimal.two_triangles` produces two distinct common neighbours inside Q.
  Hence any unchanged copy of Q is contained in the recomputed marks
  (`Minimal.witness`). The reverse direction of `Admissible.trim_witness_iff`
  uses this fact. The forward direction uses inclusion of the new marks in
  the old marks and intrinsic minimality. Both directions retain Q itself.
* `Admissible.trim` deletes exactly the negative edges. A touched triangle
  loses an edge and keeps a positive edge. Every triangle through that
  positive edge was touched, so the retained edge is bare. This is why
  safety pulls back even on destroyed triangles. `sign_until_stable`
  minimises ordered edges among `TrimTo` hosts. Then `complete_gaps`
  minimises ordered missing pairs among `FillTo` hosts. An addition cannot
  create a triangle, hence `Gap.fill_marked` is an equality and
  `Gap.fill_noSigning_iff` excludes revival.
* `safe_neighbourhood` bounds each degree by 13 via the cap. For each
  neighbour of a root, count that neighbour and its neighbours except
  the root. These sets cover all other vertices and each has size at
  most 13. `moore_bound`, `diameter_bound` and `degree_ge` give
  66 ≤ 13d and d ≥ 6 in the completed host.

### Invariants

| Quantity | Signing G → J | Completion J → H | Checked reason |
|---|---|---|---|
| Host edges | Decrease strictly per step | Increase strictly per step | `Admissible.trim_decreases`, `Gap.fill_decreases` |
| Triangle set | Can only shrink | Equal | `TrimTo.sub`, `Tri.mono`, `FillTo.tri_iff` |
| Bare edges | Persist | Persist | `TrimTo.bare`, `FillTo.bare` |
| Bare degrees, high vertex set and high count | Nondecreasing | Nondecreasing | `bareDegree_mono`, `high_mono`, `highCount_mono` |
| Marked edges | Can only shrink | Equal | `Sub.marked_mono`, `FillTo.marked_eq` |
| Safe subsets | Pull back | Pull back | `TrimTo.safe`, `FillTo.safe` |
| K₄-freeness, cap and noncolourability | Preserved | Preserved | `reduce` |
| All labelled minimal witnesses | Equal | Equal | `TrimTo.witness_iff`, `FillTo.witness_iff` |
| Critical union R and support A | Equal | Equal | `critical_eq`, `active_eq` |
| a, E, T | Equal | Equal | `transfer_counts` |
| Induced excess e | Nonincreasing | Equal by unchanged marks and A | `transfer_counts`, `FillTo.marked_eq` |
| Active debt D | Nonincreasing | Nonincreasing | `transfer_counts` |
| X | Nondecreasing | Nondecreasing | `transfer_counts` |

[Invariants.lean](Invariants.lean) defines a = |A|, E = Σ deg_R − 8a,
T = a + E, e = Σ over A of marked degrees within A minus 8a,
D = 5a − Σ over A of bare degrees, and X = Σ max(0, b − 9).
E, e and D use integers to keep these identities valid before any
critical degree theorem. A lower bound on reduced X or h alone gives no
such lower bound on the original host. Total degrees have no asserted
direction across both steps. `degree_split` holds at each host. No
optimisation of the choice between a signing and its opposite is used.

## Dependencies and review of the project sources

The comparison revision was `d9995555a61d1c5cf8ebc093d3e559b0aa1556c7`.
The isolated checkout started at `ccec556ccccc8a97c5959b612277de6b773c6dda`.
Changes since comparison were confined to the build record at
`f8fba8e` and the H39 research directory. No H39 result has been replayed
or used here. The mathematical reference is the reducing-the-host section
of [MiddleAudit.md](../../order67_unified_interval/integration/MiddleAudit.md)
with [Proof.md](../../order67_unified_interval/integration/Proof.md) and
[JointProof.md](../../order67_unified_interval/integration/JointProof.md) for
the coordinates and scope.

| Module | Direct imports within this package | Role |
|---|---|---|
| Basic | Lean Init only | Graph, Bare, marked, Safe, Good, Minimal, Witness |
| Degrees | Basic | Counts, degree split, safe neighbourhood, diameter estimate |
| Signing | Basic | Partial assignments, extension, witness avoidance |
| TwoTriangles | Basic | One-edge extension and two internal completions |
| Deletion | Signing, TwoTriangles | Trim, safety, strict loss and witness equivalence |
| Completion | Signing | Gap addition, unchanged marks and triangles |
| Finite | Degrees | Ordered pairs, minimisation and witness extraction |
| Stages | Deletion, Completion, Finite | Separate termination and transfer theorems |
| Host | Stages | `reduce`, `reduce67` |
| Invariants | Host | Critical union, support and numerical consequences |
| Presentation | Host | Membership, cardinality, clique and restriction equivalences |
| NormalForm | Presentation | `noSigning_iff` in the project convention |
| Sanity | NormalForm | Two disjoint triangles and a two-vertex restriction |
| Consumer | Host, Invariants, NormalForm, Sanity | Type checks and axiom reports |

Source inspection found `trim_partial_edge_coloring` in `Order67LinkTrimming.lean`
and `add_bare_edge` (in namespace `Erdos151.Order67`) and
`Order67NormalForm.lean`'s `exists_bare_maximal_counterexample_normal_form`.
Their existential outputs do not assert equality of all labelled witnesses.
The latter selects an extremal host among capped K₄-free graphs.
`Generalisation12.Luna.labelOriginal` uses ambient bare labels.
`G11.marked_original_eq_nonbare` identifies the original marked graph.
The comparison lemmas `kept_triangle_free` and `kept_safe` there are private
and unnecessary here. `LinkBounds.two_step_degree_bound` takes diameter
two and a uniform degree bound. The separate theorem
`LinkBounds.diameter_two_of_maximal` assumes a maximal triangle-free graph.
`G14.exists_minimal_uncolourable_core` assumes K₄-freeness and noncolourability,
and `G14.two_triangles_of_minimal` takes minimality and noncolourability.
`G14.original_counterexample_critical_marked_core` additionally requires
`highCount G ≤ 13`. None of these sources is imported.

## Remaining adapters for the project statement

Use a focused client with available Mathlib and project objects. The
following conversions have **not** been compiled against those objects.

1. Map a `SimpleGraph (Fin n)` to `Graph (Fin n)` using `Adj`, its symmetry
   and irreflexivity. Pack a result back using `Adj := H.adj`,
   `symm.symm := fun _ _ h => H.symm h` and
   `loopless.irrefl := H.loopless`. Prove round trips by adjacency
   extensionality. Then `Sub` is pointwise subgraph inclusion.
2. Instantiate `count_eq_length` with `T.toList`, its nodup and membership
   lemmas and `T.toList.length = T.card`. Use `Finset.univ.filter S` to
   represent an arbitrary predicate. `k4free_iff` rules out exactly a
   predicate of count four with pairwise adjacency of distinct members.
   Translate that condition to `SimpleGraph.IsNClique 4` on the corresponding
   finset in both directions. Instantiate `cap_iff` with those same finset
   data. `safe_iff` has the triangle orientation of
   `Erdos151.Order67.Safe` in `Order67Reduction.lean`. The bare predicate
   agrees by definition with `Order67BareEdges.lean`.
3. Apply the count lemma to `neighborFinset v`, the bare-neighbour filter
   and the filter at bare degree ≥6 to identify `degree`, `bareDegree` and
   `highCount`. Use `card_neighborFinset_eq_degree` for ordinary degrees.
   `complete_iff` changes the common-neighbour orientation for `DiameterTwo`.
4. `inherited_iff` matches the adjacency of `Residual.nonbareGraph G f`
   in `ResidualComparison.lean`. Take the identity embedding at the
   original and completed hosts. `marked_iff` alternatively gives the
   labels of `markedGraph (labelOriginal G)`. The clauses of `Good` are
   exactly those of `RootedColoring.GoodEdgeColoring` in
   `RootedSpokeExtension.lean` on the corresponding adjacency. Transfer
   the existential colour function unchanged. `noSigning_iff` uses the
   same formula as the signing conclusion in `Order67NormalForm.lean`
   after unfolding both `triangleHasColor` definitions.
5. Transport `Witness` by the two graph conversions, quantifying over
   **all** spanning Q and J. Under J ≤ Q, proper inclusion is equivalent
   to smaller `edgeFinset.card` by strict inclusion of finite edge sets
   and extensionality. This connects the project G14 premise. The
   internal `minimal_iff` uses ordered pairs, so no equality between the
   ordered and unordered counts is required.

Apply `reduce67` once these input and output conversions are available.
A graph-to-arithmetic coverage theorem, certificate soundness and any
conclusion about the order-67 threshold remain independent obligations.

## Focused reproduction

Run from the repository root with Python 3 and the pinned Lean executable.
The runner checks the compiler version, creates a fresh temporary output
directory, sets `LEAN_PATH` to it, compiles only the 13 modules above
the consumer, then checks the consumer in a separate Lean process. No
Lake command, external package, project object or background build is used.

```bash
LEAN=/absolute/path/to/lean-4.33.1/bin/lean python3 order67_lean/reduction/check.py
```

If the pinned `lean` is on PATH, omit `LEAN=...`. On Windows PowerShell
set `$env:LEAN` to the absolute path of `lean.exe`, set
`$env:PYTHONUTF8 = '1'`, then run `python order67_lean/reduction/check.py`.
The equivalent commands for one source and the separate consumer are
shown below. Use the table order for each source before the consumer.

```bash
export LEAN_PATH="$(mktemp -d)"
mkdir -p "$LEAN_PATH/order67_lean/reduction"
for m in Basic Degrees Signing TwoTriangles Deletion Completion Finite Stages Host Invariants Presentation NormalForm Sanity
do
  f="order67_lean/reduction/$m"
  lean -j1 -s65536 -DwarningAsError=true --root="$PWD" -o "$LEAN_PATH/$f.olean" "$f.lean" || exit 1
done
lean -j1 -s65536 -DwarningAsError=true --root="$PWD" order67_lean/reduction/Consumer.lean
```

### Verification record

The private Linux run used Lean 4.33.1, commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and Python 3.12.16.
The Linux release archive SHA-256 was
`890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`.
The [build manifest](../build/dependency_manifest.json) records Formal
Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474` for the Windows environment.
That object tree was unavailable here. Focused imports of
`Mathlib.Combinatorics.SimpleGraph.Basic` and `Order67Reduction` failed
with unknown module prefixes. Neither dependency was built. The paused
audits and the FrontierReduction issue are outside this package.

One fresh run took **6.448 s** total. Measured seconds per process were
Basic 0.337, Degrees 0.600, Signing 0.325, TwoTriangles 0.363, Deletion
0.346, Completion 1.012, Finite 0.479, Stages 0.365, Host 0.350,
Invariants 0.378, Presentation 0.749, NormalForm 0.337, Sanity 0.440
and Consumer 0.364. The runner prints the full signatures, collects the
consumer's named reports in order and fails on a missing report or an
axiom outside the allowed set.

| Consumer axiom set | Reports |
|---|---:|
| None | 9 |
| `propext` | 2 |
| `propext`, `Quot.sound` | 13 |
| `propext`, `Classical.choice`, `Quot.sound` | 33 |

The last row includes `reduce67`, `reduce`, `transfer_counts` and
`noSigning_iff`. All **57** reports passed. `Sanity.untouched`,
`Sanity.destroyed`, `Sanity.bare_addition` and `Sanity.inherited_only`
check the untouched component, both surviving bare edges in the signed
component, the added edge and unchanged marks, and the loss of a triangle
witness upon restriction. Only small finite facts use kernel `decide`.
