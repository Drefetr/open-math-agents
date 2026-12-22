# Minimal witnesses and inherited colourings

Import `order67_lean.witness.Core` and open `Erdos151.Order67.Reduction` and
`Erdos151.Order67.WitnessCore`. The proofs use Lean 4.33.1, Init and the
published relation model. They apply on `Fin n`, with a convenience theorem
on `Fin 67`. The general restoration argument allows any vertex type.

**Checked result.** For an individual minimal witness Q of a K₄-free host G,
every nonisolated vertex has degree at least eight in Q. Under the safe cap
all these vertices have bare degree at most five in G. Thus
N ≤ a ≤ n − h. A supplied order floor q and noncolourability of the ambient
marks give q + h ≤ n. Any restriction with fewer than q lows is colourable
with the original marks. No range assumption on h is used.

## Lean 08 interface

For a chosen exterior S use the same G throughout. Here are the definitions
and the principal types from [Counting.lean](Counting.lean) and [Core.lean](Core.lean).

```lean
variable {n q : Nat} {G : Graph (Fin n)} {S : Fin n → Prop}

noncomputable def order (Q : Graph (Fin n)) := count (support Q)
def OrderFloor (G : Graph (Fin n)) (q : Nat) : Prop :=
  ∀ Q, Witness G Q → q ≤ order Q
noncomputable def lowsIn (G : Graph (Fin n)) (S : Fin n → Prop) :=
  count (fun v => S v ∧ bareDegree G v ≤ 5)

theorem colourable_of_few_lows (h4 : K4Free G) (cap : Cap G)
    (floor : OrderFloor G q) (few : lowsIn G S < q) :
    Colourable (inherited G S)

theorem good_on_subset (h4 : K4Free G) (cap : Cap G)
    (floor : ∀ Q, Witness G Q → q ≤ count (support Q))
    (few : count (fun v => S v ∧ bareDegree G v ≤ 5) < q) :
    ∃ c, Good (pull (marked G) (@Subtype.val (Fin n) S)) c

theorem floor_add_highCount67 {H : Graph (Fin 67)} (h4 : K4Free H) (cap : Cap H)
    (floor : OrderFloor H q) (bad : ¬ Colourable (marked H)) :
    q + highCount H ≤ 67
```

* For a 41-set with at most 15 lows, the first theorem works already with
  a supplied floor 16. The second returns a symmetric colour function on
  the subtype. Fix that same function for the exterior comparisons.
  Neither call requires a noncolourability assumption. For the separate
  colouring of Q with one vertex deleted use `colourable_without_vertex w.2 hv`.
* `orderFloor_iff_few_lows` proves the converse as well. Test the colouring
  guarantee on the support of each witness. The inequality on lows is strict.
* To extract a witness use `Reduction.noncolourable_iff_witness.mp bad`.
  `add_highCount_of_witness` takes one such witness, its individual order
  inequality and `LowSupport G`. `lowSupport h4 cap` supplies that last premise.
  `floor_add_highCount` and its 67 specialization extract one internally.
  A floor on the union alone cannot justify the exterior argument.
* `orderFloor_iff_of_witness_iff` transports an individual floor along the
  labelled equivalence in `Reduction.reduce67`. Count highs in the host
  receiving that floor. [Consumer.lean](Consumer.lean) derives
  h₀ ≤ h and q + h ≤ 67 in that order. It also checks h ≤ 40 for a supplied
  floor 27 and h ≤ 39 for a supplied floor 28.

The next exterior proof must construct the 41-set, count its lows and supply
the required floor in the correct range. No floor 16, 21, 27 or 28 is proved
here. The transfer of private contact estimates, graph coverage, high-count
exclusions, Mathlib adapters and the Ramsey threshold are separate obligations.

## Proof and assumptions

[Basic.lean](Basic.lean) uses spanning relations. `support Q x` means
`∃ y, Q.adj x y`, equivalent to positive degree by `support_iff_degree_pos`.
The union predicate is `Reduction.active G` and a is `Reduction.supportSize G`.
`inherited G S` restricts `marked G` on both endpoints. A completing vertex
may lie outside S. No recomputation of labels takes place.

[Restriction.lean](Restriction.lean) proves `surviving_iff` by retaining
intrinsic `Minimal Q` in both directions. `sub_own_support` gives inclusion
in the induced ambient marks. For the key equivalence
`noncolourable_inherited_iff`, minimize directly in the spanning restriction
using `Reduction.exists_minimal`. Conversely, restrict any good colouring to
the surviving Q. `inherited_pull_iff` handles subtype colours by extending
with false off the retained set. These arguments require neither K₄-freeness
nor the cap.

`live_mono` is monotonicity in the retained set. `live_all` identifies
the full live set with the union support. `colourable_iff_live_empty`,
`terminal_iff_hit` and `colourable_compl_iff_hit` give both directions of
terminality, including deletion from a previous remainder.
`terminal_of_tight_floor` shows that if a ≤ q then deleting any active
vertex is terminal. `live_degree` counts inside the surviving live set and
`active_degree` counts in the critical union.

[Restore.lean](Restore.lean) defines `withoutVertex` by isolating the
centre. Given the old good colouring, `restore_vertex` tries the prescribed
two parts and flips them if an internal edge would be monochromatic with
its spokes. `OneInside` compares unordered pairs, and symmetry of the old
colouring handles the reversed edge. The three positions of the centre are
checked by rotation. All other triangles use unchanged colours. Positive
incidence makes the deletion proper, so `no_split` follows from minimality
alone.

[SmallLink.lean](SmallLink.lean) proves `split_of_le_seven` directly on a
triangle-free predicate subset. For a nonempty edge set choose a pivot of
maximum degree Δ. Extend its independent neighbourhood to a maximal
independent set A within the subset. The pivot is isolated in the complement
B of A. If |A| ≥ 3 then |B| ≤ 4. Otherwise Δ ≤ |A| ≤ 2 and maximality covers
B by the neighbourhoods of A, again giving |B| ≤ 2|A| ≤ 4. This counting
argument handles paths, cycles and isolates together. At Δ ≥ 4 there are
at most two vertices left besides the pivot in B. In general there are
at most three. Two distinct internal edges must form a path on those three
vertices. Then |A| ≤ 3, so moving the middle into A makes at most one new
internal edge. The endpoints are nonadjacent by triangle-freeness.
All steps are proofs over the original vertices and use no enumeration.

**K₄-freeness enters twice.** It passes to Q and makes its vertex links
triangle-free, giving `minimum_degree`, `minimum_positive_degree` and
`witness_degree` by restoration. It also makes the host neighbourhood
safe. Only this second use needs the cap, bounding the host degree by 13.
In `degree_add_bare`, inclusion in the marks and `degree_split` give
deg_Q(v) + b_G(v) ≤ 13. Hence `lowSupport` and `active_low` follow.
`order_bounds` counts disjoint active and high predicates.

## Reproduction and evidence

Run from the repository root with Python 3 and the release compiler on PATH,
or set `LEAN` to its absolute executable path.

```bash
python3 order67_lean/witness/check.py
```

[check.py](check.py) checks the release and revision, sets LEAN_PATH to a
new temporary directory and uses one process per source with `-j1 -s65536`
and warnings as errors. It compiles eleven reduction dependencies, the six
proof modules and two test modules. It checks [Consumer.lean](Consumer.lean)
and [Diagnostics.lean](Diagnostics.lean) separately. Neither tests nor
diagnostics are imported by Core. The verifier checks the names and order
of all public definition and theorem reports and rejects unexpected axioms.
No broad or historical build is involved.

[Cycle.lean](Cycle.lean) verifies the five-cycle wheel, an explicit split,
the necessity of one exceptional edge and failure of the constant partition.
[Boundary.lean](Boundary.lean) restores that wheel with an initially
conflicting orientation, excludes minimality, checks the empty restriction
and distinguishes the two retained vertices of a triangle from its isolate.
The retained edge loses its mark if labels are recomputed.

One clean Linux run with Python 3.12.16 and Lean 4.33.1
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6` took **13.906 s**,
including 1.026 s for SmallLink. All **70** reports passed.

| Transitive axioms | Reports |
|---|---:|
| None | 20 |
| propext | 7 |
| propext, Quot.sound | 2 |
| propext, Classical.choice, Quot.sound | 41 |

The isolated checkout started at `eedfba756acb5a3a456ab20371acb92c81184b0b`.
Only the audit was added after comparison
`e7c4798da4f158a6c5b6b55aa72b9a7f86573c89`. The reduction is unchanged
from `ffdf9d65a5fc162fb5ead5e88f34303a2ec76d5c`.
The [manifest](../build/dependency_manifest.json) gives Formal Conjectures
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. Neither package is imported
or needed in this check.

The [manuscript](../../order67_unified_interval/manuscript/README.md)
§§2 and 4 and [ledger](../../order67_unified_interval/manuscript/Dependencies.tsv)
motivate the critical degree and the counting steps in floor25 and r13.
The [audit route](../audit/Routes.md) proposes the exterior application.
[Order67G11Live.lean](../../Order67G11Live.lean) uses a richer critical
package. [Order67Generalisation14CriticalCore.lean](../../Order67Generalisation14CriticalCore.lean)
assumes at most 13 highs in its original-host theorem. Neither historical
module nor any archived calculation is imported here.
