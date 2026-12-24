import GeneralColourability
import GeneralContactEstimates
import GeneralAllowance
import order67_lean.master.FloorSeeds
import order67_lean.witness.Core
import Mathlib

/-! # General lower-layer facts and retained contact inputs

This module generalizes `order67_lean/master/Lower.lean` to an
arbitrary ambient order `n`.

The order-67 file uses the fixed constants `27`, `18`, `37`, `24`, `28`, and
`32`, together with the comparison rank bound `26, 31, 18, 64, 102`.  Here:

* `FactsParams n` exposes the order floor, support floor, excess bound, and
  rank bound as parameters;
* `Fixed G P` and `Local P` mirror the order-67 `Fixed` and `Local`
  structures, with the remaining lower-density obligations exposed as
  explicit `Local` fields;
* `Facts G P` mirrors the order-67 `Facts` structure on `n` vertices;
* `facts` and `fixed_facts` generalize the order-67 theorem pair producing
  `Facts G P` from `Local`, `Bad`/`Fixed`, and an order floor;
* `Lower n` (with `LowerWithParams P` as its parameter-indexed form),
  `StageData`, `through26` through `through32`, `fixed`, and
  `lower33` generalize the high-count exclusion endpoint of
  `order67_lean/master/Lower.lean`, with the remaining finite exclusion
  certificates exposed as explicit `Lower` fields while the parametric
  contact estimate and allowance bound are carried into every stage;
* `Links`, `Retains`, `Retained`, and `Saturated` mirror the retained-link
  data from the order-67 lower-price layer;
* `ContactSources` and `ContactInputs` package the completed-graph contact-row
  data, and `contact_inputs` converts a retained link assignment into that
  package; `contact_inputs_inequality` then invokes the already-parametric
  contact estimate `GeneralContactEstimates.contact_inequality_of_floor_fuel`.

The remaining local graph estimates (the analogues of the order-67
`heavy_residuals`, `physical_floor`, `active_five`, `fuel_split`, `pure_lifts`,
`pure_floors`, `pure_eleven`, and the small link census) remain explicit in
`ContactSources`.  Nothing here postulates them globally, and no `sorry` is
introduced.
-/

namespace Erdos151.GeneralLower

open scoped Classical
open Erdos151.General
open Erdos151.GeneralContactEstimates

/- ## General graph facts -/

/-- A graph colouring predicate on a single graph (not yet marked). -/
def GraphColourable {n : ℕ} (Q : SimpleGraph (Fin n)) : Prop :=
  ∃ c : Fin n → Fin n → Bool, Erdos151.General.GoodColouring Q c

/-- Minimal non-colourable spanning subgraph, the parametric analogue of the
order-67 `Reduction.Minimal` predicate. -/
def Minimal {n : ℕ} (Q : SimpleGraph (Fin n)) : Prop :=
  ¬ GraphColourable Q ∧
  ∀ J : SimpleGraph (Fin n),
    (∀ ⦃x y : Fin n⦄, J.Adj x y → Q.Adj x y) →
    ¬ (∀ ⦃x y : Fin n⦄, Q.Adj x y → J.Adj x y) →
    GraphColourable J

/-- A witness is a minimal non-colourable spanning subgraph of the marked
graph, matching the order-67 `Reduction.Witness` definition. -/
def Witness {n : ℕ} (G Q : SimpleGraph (Fin n)) : Prop :=
  (∀ ⦃x y : Fin n⦄, Q.Adj x y → (markedGraph G).Adj x y) ∧ Minimal Q

/-- Order of a witness: the number of its non-isolated vertices. -/
noncomputable def order {n : ℕ} (Q : SimpleGraph (Fin n)) : ℕ :=
  gcount (fun v : Fin n => ∃ y : Fin n, Q.Adj v y)

/-- Twice the edge count, written as the sum of degrees. -/
noncomputable def twice {n : ℕ} (Q : SimpleGraph (Fin n)) : ℤ :=
  ∑ v : Fin n, (graphDegree Q v : ℤ)

/-- Excess of a witness, mirroring `Lower33.exc`. -/
noncomputable def exc {n : ℕ} (Q : SimpleGraph (Fin n)) : ℤ :=
  twice Q - 8 * (order Q : ℤ)

/-- An order floor on all witnesses of `G`. -/
def OrderFloor {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) : Prop :=
  ∀ Q : SimpleGraph (Fin n), Witness G Q → q ≤ order Q

/-- The union of all witness supports, matching `Reduction.active`. -/
def active {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  ∃ Q : SimpleGraph (Fin n), Witness G Q ∧ ∃ y : Fin n, Q.Adj v y

/-- Number of active vertices, the parametric `supportSize`. -/
noncomputable def supportSize {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  gcount (active G)

/-- The marked graph induced on the active support, matching `Lower33.J`. -/
def J {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj x y := (markedGraph G).Adj x y ∧ active G x ∧ active G y
  symm.symm := by
    rintro x y ⟨e, hx, hy⟩
    exact ⟨(markedGraph G).adj_symm e, hy, hx⟩
  loopless.irrefl := fun x ⟨e, _, _⟩ => G.irrefl e.1

/-- Parametric rank bound, mirroring `Lower33.RankBound`. -/
def RankBound {n : ℕ} (G : SimpleGraph (Fin n))
    (orderLo orderHi excessBound orderCoeff excessCoeff : ℕ) : Prop :=
  ∀ Q : SimpleGraph (Fin n), Witness G Q →
    orderLo ≤ order Q → order Q ≤ orderHi → exc Q ≤ (excessBound : ℤ) →
    (orderCoeff : ℤ) * (order Q : ℤ) ≤ (excessCoeff : ℤ) * exc Q

/-- Diameter-two completion condition, mirroring `Reduction.Complete`. -/
def Complete {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ x y : Fin n, x ≠ y → ¬ G.Adj x y →
    ∃ z : Fin n, G.Adj x z ∧ G.Adj y z

/-- Triangle-touch predicate for a partial signing, mirroring
`Erdos151.Order67.Reduction.triangleHasColor`. -/
def triangleHasColor {n : ℕ} (s : Fin n → Fin n → Option Bool) (b : Bool)
    (x y z : Fin n) : Prop :=
  s x y = some b ∨ s x z = some b ∨ s y z = some b

/-- Parametric no-signing condition, mirroring the order-67 adapter
`Erdos151.Order67.Adapters.NoSigning` on the marked graph of `G`. -/
def NoSigning {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ sign : Fin n → Fin n → Option Bool, (∀ a b, sign a b = sign b a) →
    (∀ a b, graphBare G a b → sign a b ≠ some false) →
    (∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c →
      (triangleHasColor sign false a b c ↔
        triangleHasColor sign true a b c)) →
    ¬ ∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ sign a b = some false

/-- Basic non-colourable capped host data.  The first cap is the contact
degree cap `degreeCap n`; `safeCap` records the actual safe-set cap
`H n - 1` from which the high-degree threshold is derived. -/
structure Bad {n : ℕ} (G : SimpleGraph (Fin n)) : Prop where
  free : G.CliqueFree 4
  cap : graphCap G (degreeCap n)
  safeCap : graphCap G (safeSetCap n)
  bad : ¬ Erdos151.General.Colourable G

/-- Parameters of the general `Facts` package.

At order 67 these are instantiated with order floor `27`, support floor `27`,
excess bound `18`, and the comparison rank bound
`(26, 31, 18, 64, 102)`. -/
structure FactsParams (n : ℕ) where
  orderFloor : ℕ
  supportFloor : ℕ
  excessBound : ℕ
  rankBound : SimpleGraph (Fin n) → Prop

/-- General counterpart of the order-67 `Fixed` structure.

The order-67 fields `26 ≤` / `≤ 32` high vertices are represented
parametrically as `P.orderFloor - 1` and `P.supportFloor + 5`; at
`factsParams67` these are exactly `26` and `32`. -/
structure Fixed {n : ℕ} (G : SimpleGraph (Fin n)) (P : FactsParams n) :
    Prop extends Bad G where
  stop : NoSigning G
  done : Complete G
  low : highCountThreshold n - 7 ≤ graphHighCount G
  high : graphHighCount G ≤ highCountThreshold n - 1

/-- General counterpart of `order67_lean.master.Lower.Facts`.

The derived auxiliary thresholds keep the order-67 offsets so that the
`n = 67` specialization is exact:

* strictness threshold `supportFloor + 10 = 37`;
* spanning threshold `excessBound + 6 = 24`;
* skipped middle `supportFloor + 1 = 28` through `supportFloor + 5 = 32`. -/
structure Facts {n : ℕ} (G : SimpleGraph (Fin n)) (P : FactsParams n) :
    Prop extends Bad G where
  floor : OrderFloor G P.orderFloor
  size : P.supportFloor ≤ supportSize G
  top : supportSize G + graphHighCount G ≤ n
  rank : P.rankBound G
  individual : ∀ Q : SimpleGraph (Fin n), Witness G Q →
    (P.excessBound : ℤ) ≤ exc Q
  bottom : (P.excessBound : ℤ) ≤ exc (J G)
  even : exc (J G) % 2 = 0
  strict : supportSize G ≤ P.supportFloor + 10 →
    (supportSize G : ℤ) < 2 * exc (J G)
  span : exc (J G) ≤ (P.excessBound : ℤ) + 6 →
    ∀ Q : SimpleGraph (Fin n), Witness G Q → order Q = supportSize G
  skip : exc (J G) ≤ (P.excessBound : ℤ) →
    supportSize G ≤ P.supportFloor + 1 ∨
      P.supportFloor + 5 ≤ supportSize G

/-- The exact order-67 parameter tuple. -/
abbrev factsParams67 : FactsParams 67 where
  orderFloor := 27
  supportFloor := 27
  excessBound := 18
  rankBound := fun G => RankBound G 26 31 18 64 102

/-- Canonical parameter tuple indexed by the ambient order.

It keeps the order-67 parameter constants so that the structured
`GeneralLower.Lower n` interface specializes definitionally to
`factsParams67` at `n = 67`. -/
abbrev defaultParams (n : ℕ) : FactsParams n where
  orderFloor := 27
  supportFloor := 27
  excessBound := 18
  rankBound := fun G => RankBound G 26 31 18 64 102

/-- The canonical parameter tuple is definitionally the exact order-67 tuple. -/
theorem defaultParams_at_67 : defaultParams 67 = factsParams67 :=
  rfl

/-- The order-67 parameter tuple reduces to the exact constants of the
order-67 `Facts` structure. -/
theorem factsParams67_values :
    factsParams67.orderFloor = 27 ∧
      factsParams67.supportFloor = 27 ∧
      factsParams67.excessBound = 18 ∧
      factsParams67.supportFloor + 10 = 37 ∧
      factsParams67.excessBound + 6 = 24 ∧
      factsParams67.supportFloor + 1 = 28 ∧
      factsParams67.supportFloor + 5 = 32 := by
  decide

/-- The `Fixed` bounds at order 67 are exactly `26` and `32`. -/
theorem fixedParams67_values :
    factsParams67.orderFloor - 1 = 26 ∧
      factsParams67.supportFloor + 5 = 32 := by
  decide

/- ## General lower-density facts -/

/-- Excess is even on every finite simple graph.  This is the parametric form
of `Erdos151.Order67.LowerDensity.even_exc` and
`Erdos151.Order67.LowerPrices.internal_even`. -/
theorem even_exc {n : ℕ} (Q : SimpleGraph (Fin n)) : exc Q % 2 = 0 := by
  classical
  have hdeg : ∀ v : Fin n, graphDegree Q v = Q.degree v := by
    intro v
    simp [graphDegree, SimpleGraph.degree, SimpleGraph.neighborFinset]
  have htwice : twice Q = 2 * (Q.edgeFinset.card : ℤ) := by
    unfold twice
    calc
      (∑ v : Fin n, (graphDegree Q v : ℤ)) =
          ∑ v : Fin n, (Q.degree v : ℤ) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [hdeg v]
      _ = ((∑ v : Fin n, Q.degree v : ℕ) : ℤ) := by simp
      _ = ((2 * Q.edgeFinset.card : ℕ) : ℤ) := by
        rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
      _ = 2 * (Q.edgeFinset.card : ℤ) := by omega
  unfold exc
  rw [htwice]
  omega

/-- The parametric form of `internal_even`: the excess of the marked active
support is even. -/
theorem internal_even {n : ℕ} (G : SimpleGraph (Fin n)) :
    exc (J G) % 2 = 0 :=
  even_exc (J G)

/-- Every witness support is contained in the active support.  This is the
parametric form of `Erdos151.Order67.WitnessCore.order_le_supportSize`. -/
theorem Witness.order_le_supportSize {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (w : Witness G Q) : order Q ≤ supportSize G := by
  unfold order supportSize
  apply gcount_mono
  intro v hv
  obtain ⟨y, e⟩ := hv
  exact ⟨Q, w, y, e⟩

/-- The order-67 relation presentation of an arbitrary `n`-vertex graph. -/
def toOrderGraph {n : ℕ} (Q : SimpleGraph (Fin n)) :
    Erdos151.Order67.Reduction.Graph (Fin n) where
  adj := Q.Adj
  symm := fun h => Q.adj_symm h
  loopless := fun _ h => Q.irrefl h

/-- The inverse view, used to transport minimality tests. -/
def ofOrderGraph {n : ℕ} (J : Erdos151.Order67.Reduction.Graph (Fin n)) :
    SimpleGraph (Fin n) where
  Adj := J.adj
  symm.symm := fun _ _ h => J.symm h
  loopless.irrefl := fun x h => J.loopless x h

private theorem orderColourable_of_graphColourable {n : ℕ}
    {H : SimpleGraph (Fin n)} (hc : GraphColourable H) :
    Erdos151.Order67.Reduction.Colourable (toOrderGraph H) := by
  obtain ⟨c, hc⟩ := hc
  exact ⟨c, ⟨hc.1, fun x y z hxy hyz hzx => hc.2 x y z hxy hyz hzx⟩⟩

private theorem graphColourable_of_orderColourable {n : ℕ}
    {H : SimpleGraph (Fin n)}
    (hc : Erdos151.Order67.Reduction.Colourable (toOrderGraph H)) :
    GraphColourable H := by
  obtain ⟨c, hc⟩ := hc
  exact ⟨c, ⟨hc.1, fun x y z hxy hyz hzx => hc.2 x y z hxy hyz hzx⟩⟩

/-- Edge-minimal non-colourability transports to the order-67 relation
presentation. -/
private theorem orderMinimal_of_minimal {n : ℕ} {Q : SimpleGraph (Fin n)}
    (m : Minimal Q) :
    Erdos151.Order67.Reduction.Minimal (toOrderGraph Q) := by
  constructor
  · intro hc
    exact m.1 (graphColourable_of_orderColourable hc)
  · intro J sub proper
    let Js : SimpleGraph (Fin n) := ofOrderGraph J
    have hsub : ∀ ⦃x y⦄, Js.Adj x y → Q.Adj x y :=
      fun _ _ h => sub h
    have hproper : ¬ (∀ ⦃x y⦄, Q.Adj x y → Js.Adj x y) := by
      intro rev
      exact proper (fun _ _ h => rev h)
    obtain ⟨c, hc⟩ := m.2 Js hsub hproper
    exact ⟨c, ⟨hc.1, fun x y z hxy hyz hzx => hc.2 x y z hxy hyz hzx⟩⟩

theorem toOrderGraph_ofOrderGraph {n : ℕ}
    (J : Erdos151.Order67.Reduction.Graph (Fin n)) :
    toOrderGraph (ofOrderGraph J) = J := by
  cases J with
  | mk adj symm loopless => rfl

/-- The two colourability predicates agree under the relation presentation. -/
theorem graphColourable_iff_orderColourable {n : ℕ}
    {H : SimpleGraph (Fin n)} :
    GraphColourable H ↔ Erdos151.Order67.Reduction.Colourable (toOrderGraph H) :=
  ⟨orderColourable_of_graphColourable, graphColourable_of_orderColourable⟩

/-- Minimality transports in both directions under the relation presentation. -/
theorem minimal_iff_orderMinimal {n : ℕ} {Q : SimpleGraph (Fin n)} :
    Minimal Q ↔ Erdos151.Order67.Reduction.Minimal (toOrderGraph Q) := by
  constructor
  · exact orderMinimal_of_minimal
  · intro m
    constructor
    · intro hc
      exact m.1 ((graphColourable_iff_orderColourable).mp hc)
    · intro J sub proper
      let Jo : Erdos151.Order67.Reduction.Graph (Fin n) := toOrderGraph J
      have hsub : Erdos151.Order67.Reduction.Sub Jo (toOrderGraph Q) :=
        fun _ _ h => sub h
      have hproper : ¬ Erdos151.Order67.Reduction.Sub (toOrderGraph Q) Jo := by
        intro rev
        exact proper (fun _ _ h => rev h)
      obtain ⟨c, hc⟩ := m.2 Jo hsub hproper
      exact (graphColourable_iff_orderColourable).mpr ⟨c, hc⟩

/-- The marked graphs agree under the relation presentation. -/
private theorem marked_toOrderGraph_iff {n : ℕ} (G : SimpleGraph (Fin n))
    (x y : Fin n) :
    (Erdos151.Order67.Reduction.marked (toOrderGraph G)).adj x y ↔
      (markedGraph G).Adj x y :=
  Iff.rfl

/-- A relation-presentation witness on `toOrderGraph G` yields a general witness. -/
theorem witness_of_orderWitness {n : ℕ} {G : SimpleGraph (Fin n)}
    {J : Erdos151.Order67.Reduction.Graph (Fin n)}
    (w : Erdos151.Order67.Reduction.Witness (toOrderGraph G) J) :
    Witness G (ofOrderGraph J) := by
  have hm : Erdos151.Order67.Reduction.Minimal (toOrderGraph (ofOrderGraph J)) := by
    rw [toOrderGraph_ofOrderGraph]
    exact w.2
  refine ⟨?_, (minimal_iff_orderMinimal).mpr hm⟩
  intro x y hxy
  exact (marked_toOrderGraph_iff G x y).mp (w.1 hxy)

/-- A general witness yields a relation-presentation witness on `toOrderGraph G`. -/
theorem orderWitness_of_witness {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (w : Witness G Q) :
    Erdos151.Order67.Reduction.Witness (toOrderGraph G) (toOrderGraph Q) := by
  refine ⟨?_, (minimal_iff_orderMinimal).mp w.2⟩
  intro x y hxy
  exact w.1 hxy

/-- Non-colourability of a finite graph is equivalent to the existence of a
minimal non-colourable witness.  This generalizes the order-67 finite
minimisation theorem `Reduction.noncolourable_iff_witness` to an arbitrary
ambient order, and discharges `Local.noncolourableWitness`. -/
theorem noncolourable_iff_witness {n : ℕ} {G : SimpleGraph (Fin n)} :
    ¬ Erdos151.General.Colourable G ↔ ∃ Q, Witness G Q := by
  have hred := Erdos151.Order67.Reduction.noncolourable_iff_witness
    (G := toOrderGraph G)
  constructor
  · intro bad
    have hbad : ¬ Erdos151.Order67.Reduction.Colourable
        (Erdos151.Order67.Reduction.marked (toOrderGraph G)) := by
      intro hc
      obtain ⟨c, hc⟩ := hc
      refine bad ⟨c, hc.1, ?_⟩
      intro a b e hab hbc hca
      exact hc.2 a b e hab hbc hca
    obtain ⟨J, w⟩ := hred.mp hbad
    exact ⟨ofOrderGraph J, witness_of_orderWitness w⟩
  · rintro ⟨Q, w⟩ hc
    have hc' : Erdos151.Order67.Reduction.Colourable
        (Erdos151.Order67.Reduction.marked (toOrderGraph G)) := by
      obtain ⟨c, hc⟩ := hc
      exact ⟨c, hc.1, fun a b e hab hbc hca => hc.2 a b e hab hbc hca⟩
    exact hred.mpr ⟨toOrderGraph Q, orderWitness_of_witness w⟩ hc'

/-- Exact order-67 specialization of the witness-existence theorem. -/
theorem noncolourable_iff_witness_at_67 {G : SimpleGraph (Fin 67)} :
    ¬ Erdos151.General.Colourable G ↔ ∃ Q, Witness G Q :=
  noncolourable_iff_witness

/-- A witness of a `K₄`-free host is `K₄`-free in the order-67 relation
presentation. -/
private theorem orderK4Free_of_witness {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) (w : Witness G Q) :
    Erdos151.Order67.Reduction.K4Free (toOrderGraph Q) := by
  intro v x y z hvx hvy hvz htri
  have qToG : ∀ ⦃a b : Fin n⦄, Q.Adj a b → G.Adj a b :=
    fun _ _ h => (w.1 h).1
  exact Erdos151.GeneralContactEstimates.graphCliqueFour_false (G := G) h4
    (qToG hvx) (qToG hvy) (qToG hvz)
    (qToG htri.1) (qToG htri.2.1) (qToG htri.2.2)

/-- The order-67 predicate cardinality agrees with `gcount`. -/
private theorem orderCount_eq_gcount {n : ℕ} (P : Fin n → Prop) :
    Erdos151.Order67.Reduction.count P = gcount P := by
  classical
  unfold Erdos151.Order67.Reduction.count gcount graphSupport
  let l := (List.finRange n).filter (fun x => decide (P x))
  have hnodup : l.Nodup :=
    List.Nodup.sublist List.filter_sublist (List.nodup_finRange n)
  have hcard : l.toFinset.card = l.length := List.toFinset_card_of_nodup hnodup
  calc
    l.length = l.toFinset.card := hcard.symm
    _ = (Finset.univ.filter P).card := by
      congr 1
      ext x
      simp [l]

/-- Parametric witness minimum-degree bound: every vertex incident with an
edge of a minimal non-colourable witness in a `K₄`-free host has witness
degree at least `8`. -/
theorem witnessDegree {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) (w : Witness G Q)
    {v y : Fin n} (hy : Q.Adj v y) : 8 ≤ graphDegree Q v := by
  have hK := orderK4Free_of_witness h4 w
  have hM := orderMinimal_of_minimal w.2
  have hv : Erdos151.Order67.WitnessCore.support (toOrderGraph Q) v := ⟨y, hy⟩
  have hdeg := Erdos151.Order67.WitnessCore.minimum_degree hK hM hv
  have hcount :
      Erdos151.Order67.Reduction.degree (toOrderGraph Q) v =
        graphDegree Q v := by
    unfold Erdos151.Order67.Reduction.degree graphDegree
    exact orderCount_eq_gcount (fun u => Q.Adj v u)
  simpa [hcount] using hdeg

/-- Every witness edge lies in the marked active-support graph `J G`. -/
theorem witness_sub_J {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (w : Witness G Q) ⦃x y : Fin n⦄ (h : Q.Adj x y) :
    (J G).Adj x y :=
  ⟨w.1 h, ⟨Q, w, y, h⟩, ⟨Q, w, x, Q.adj_symm h⟩⟩

/-- A vertex is in the support of `J G` exactly when it is active. -/
theorem support_J_iff_active {n : ℕ} {G : SimpleGraph (Fin n)} (v : Fin n) :
    (∃ y : Fin n, (J G).Adj v y) ↔ active G v := by
  constructor
  · rintro ⟨y, _, hx, _⟩
    exact hx
  · rintro ⟨Q, w, y, hy⟩
    exact ⟨y, witness_sub_J w hy⟩

/-- The marked active-support graph `J G` has minimum degree at least `8` at
every active vertex.  This is the parametric analogue of the order-67
`Lower33.minJ` and uses the discharged `witnessDegree` bound. -/
theorem active_degree_J {n : ℕ} {G : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) {v : Fin n} (hv : active G v) :
    8 ≤ graphDegree (J G) v := by
  obtain ⟨Q, w, y, hy⟩ := hv
  have hQ : 8 ≤ graphDegree Q v := witnessDegree h4 w hy
  have hmono : graphDegree Q v ≤ graphDegree (J G) v := by
    unfold graphDegree
    apply Finset.card_le_card
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact witness_sub_J w hu
  exact Nat.le_trans hQ hmono

/-- Excess as a sum of per-vertex excess contributions. -/
private theorem exc_eq_sum {n : ℕ} (H : SimpleGraph (Fin n)) :
    exc H = ∑ v : Fin n,
      ((graphDegree H v : ℤ) -
        8 * (if ∃ y : Fin n, H.Adj v y then (1 : ℤ) else 0)) := by
  classical
  have horder : (order H : ℤ) =
      ∑ v : Fin n, if (∃ y : Fin n, H.Adj v y) then (1 : ℤ) else 0 := by
    classical
    unfold order gcount graphSupport
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : ∃ y : Fin n, H.Adj x y <;> simp [h]
  unfold exc twice
  rw [horder, Finset.mul_sum, ← Finset.sum_sub_distrib]

/-- Parametric excess comparison: the excess of any witness is at most the
excess of the marked active-support graph `J G`.  This discharges the
order-67 `Lower33.exc_le` obligation and is proved from `witnessDegree` and
the induced subgraph monotonicity, without the local census. -/
theorem exc_le {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) (w : Witness G Q) :
    exc Q ≤ exc (J G) := by
  classical
  have hdegmono (v : Fin n) : graphDegree Q v ≤ graphDegree (J G) v := by
    unfold graphDegree
    apply Finset.card_le_card
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact witness_sub_J w hu
  have hzero (v : Fin n) (hq : ¬ ∃ y : Fin n, Q.Adj v y) :
      graphDegree Q v = 0 := by
    unfold graphDegree
    have hempty : Finset.univ.filter (fun u : Fin n => Q.Adj v u) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro u _ h
      exact hq ⟨u, h⟩
    simp [hempty]
  rw [exc_eq_sum Q, exc_eq_sum (J G)]
  apply Finset.sum_le_sum
  intro v _
  have hJact : (∃ y : Fin n, (J G).Adj v y) ↔ active G v :=
    support_J_iff_active v
  by_cases hv : active G v
  · have hJ : (8 : ℤ) ≤ (graphDegree (J G) v : ℤ) := by
      exact_mod_cast active_degree_J h4 hv
    have hmono : (graphDegree Q v : ℤ) ≤ (graphDegree (J G) v : ℤ) := by
      exact_mod_cast hdegmono v
    by_cases hq : ∃ y : Fin n, Q.Adj v y
    · simp [hv, hq, hJact]
      omega
    · have hQ := hzero v hq
      simp [hv, hq, hQ, hJact]
      omega
  · have hq : ¬ ∃ y : Fin n, Q.Adj v y := by
      rintro ⟨y, hy⟩
      exact hv ⟨Q, w, y, hy⟩
    have hQ := hzero v hq
    have hJ : (0 : ℤ) ≤ (graphDegree (J G) v : ℤ) := by
      exact_mod_cast Nat.zero_le (graphDegree (J G) v)
    simp [hv, hq, hQ, hJact]

/-- Under the actual safe-set cap `H n - 1`, a witness vertex of degree at
least `8` has bare degree at most `H n - 9`, hence is not high for the
safe-cap-derived threshold `H n - 8`. -/
theorem active_not_high_of_cap {n : ℕ} {G : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) (cap : graphCap G (safeSetCap n))
    {v : Fin n} (hv : active G v) : ¬ graphHigh G v := by
  classical
  obtain ⟨Q, w, y, hy⟩ := hv
  intro hhigh
  have hQdeg : 8 ≤ graphDegree Q v := witnessDegree h4 w hy
  have hmarked : graphDegree Q v ≤ graphMarkedDegree G v := by
    unfold graphDegree graphMarkedDegree gcount graphSupport
    apply Finset.card_le_card
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    simpa [graphMarkedAdj, markedGraph] using w.1 hu
  have hsplit := graphDegree_split G v
  have hcap : graphDegree G v ≤ safeSetCap n :=
    graphDegree_le_of_cap h4 cap v
  unfold graphHigh highDegreeThreshold at hhigh
  unfold safeSetCap at hcap
  omega

/-- Corrected support bound: if every active vertex lies below the
safe-cap-derived high-degree threshold, then the active support and the high
vertices are disjoint, so `supportSize + graphHighCount ≤ n`. -/
theorem supportSize_add_highCount_le {n : ℕ} {G : SimpleGraph (Fin n)}
    (hactive : ∀ v : Fin n, active G v → ¬ graphHigh G v) :
    supportSize G + graphHighCount G ≤ n := by
  unfold supportSize graphHighCount
  have h := gcount_disjoint_le
    (S := active G) (T := fun x : Fin n => graphHigh G x)
    (U := fun _ : Fin n => True)
    (fun _ _ => trivial) (fun _ _ => trivial)
    (fun x hx hh => hactive x hx hh)
  simpa [gcount_all] using h

/-- General `Local`-style hypothesis for the lower-density layer.

Each field is a parametric counterpart of a local or comparison obligation
consumed by the order-67 `facts` proof:

* `rank` mirrors `a.rank`; the witness minimum-degree and support-bound
  incidence is now discharged parametrically by `witnessDegree` and
  `supportSize_add_highCount_le` under the actual safe-set cap
  `safeSetCap n = H n - 1` and threshold `highDegreeThreshold n = H n - 8`;
* `pathFloor` and `largeFloor` supply the two branches of the individual
  excess floor (at order 67 the second branch combines `weakPrice`,
  `individual`, and parity); the witness-existence consequence of
  non-colourability is discharged by `noncolourable_iff_witness`;
* the excess comparison `exc Q ≤ exc (J G)` (the analogue of
  `Lower33.exc_le`) is discharged parametrically by `exc_le` from
  `witnessDegree`;
* `omittedGain` mirrors `LowerDensity.omittedGain` / `proper_gain`;
* `transfer` mirrors `LowerDensity.transfer`;
* `skipMiddle` mirrors `Lower33.skipMiddle`;
* `fixedFloor` mirrors the order-67 `room26` / `order27` derivation used by
  `fixed_facts`.

The witness-existence consequence of non-colourability is not an explicit
field: it is the proved theorem `noncolourable_iff_witness`.
`GeneralLocal.Local.toDensity` reconstructs this record from the reduced
structured local hypothesis using the parametric theorems for the five local
fields (`rank`, `largeFloor`, `omittedGain`, `transfer`, `fixedFloor`).
Keeping the remaining local obligations as explicit fields preserves the
conditional, auditable status of the general theorem; no global axiom or
`sorry` is introduced. -/
structure Local {n : ℕ} (P : FactsParams n) : Prop where
  supportFloor_le_orderFloor : P.supportFloor ≤ P.orderFloor
  rank : ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
    graphCap G (degreeCap n) → P.rankBound G
  pathFloor : ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
    graphCap G (degreeCap n) → OrderFloor G P.orderFloor → P.rankBound G →
    ∀ Q, Witness G Q → order Q ≤ P.orderFloor + 4 →
    (P.excessBound : ℤ) ≤ exc Q
  largeFloor : ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
    graphCap G (degreeCap n) →
    ∀ Q, Witness G Q → P.orderFloor + 4 < order Q →
    (P.excessBound : ℤ) ≤ exc Q
  omittedGain : ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
    graphCap G (degreeCap n) → OrderFloor G P.orderFloor →
    ∀ Q, Witness G Q → order Q < supportSize G →
    exc Q + 8 ≤ exc (J G)
  transfer : ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
    graphCap G (degreeCap n) → ¬ Erdos151.General.Colourable G →
    OrderFloor G P.orderFloor → supportSize G ≤ P.supportFloor + 10 →
    (supportSize G : ℤ) < 2 * exc (J G)
  skipMiddle : ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
    graphCap G (degreeCap n) → ¬ Erdos151.General.Colourable G →
    P.rankBound G → exc (J G) ≤ (P.excessBound : ℤ) →
    (∀ Q, Witness G Q → order Q = supportSize G) →
    supportSize G ≤ P.supportFloor + 1 ∨
      P.supportFloor + 5 ≤ supportSize G
  fixedFloor : ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
    graphCap G (degreeCap n) →
    highCountThreshold n - 7 ≤ graphHighCount G →
    OrderFloor G P.orderFloor

/-- Parametric generalization of `Erdos151.Order67.Master.facts`.

It derives every field of `Facts G P` from the local-density hypothesis `a`,
the capped non-colourable host data `b`, and the order floor `fl`.  At
`n = 67` and `P = factsParams67` the signature and every field are exactly
the order-67 ones. -/
theorem facts {n : ℕ} {G : SimpleGraph (Fin n)} {P : FactsParams n}
    (a : Local P) (b : Bad G) (fl : OrderFloor G P.orderFloor) : Facts G P := by
  have rank := a.rank b.free b.cap
  have hactive : ∀ v : Fin n, active G v → ¬ graphHigh G v :=
    fun v hv => active_not_high_of_cap b.free b.safeCap hv
  have top : supportSize G + graphHighCount G ≤ n :=
    supportSize_add_highCount_le hactive
  have each : ∀ Q, Witness G Q → (P.excessBound : ℤ) ≤ exc Q := by
    intro Q w
    by_cases sm : order Q ≤ P.orderFloor + 4
    · exact a.pathFloor b.free b.cap fl rank Q w sm
    · exact a.largeFloor b.free b.cap Q w (Nat.lt_of_not_ge sm)
  have span : exc (J G) ≤ (P.excessBound : ℤ) + 6 →
      ∀ Q, Witness G Q → order Q = supportSize G := by
    intro e Q w
    have hi : order Q ≤ supportSize G := Witness.order_le_supportSize w
    have lb : P.orderFloor ≤ order Q := fl Q w
    by_cases proper : order Q < supportSize G
    · have := a.omittedGain b.free b.cap fl Q w proper
      have := each Q w
      omega
    · omega
  obtain ⟨Q, w⟩ := noncolourable_iff_witness.mp b.bad
  have size : P.supportFloor ≤ supportSize G :=
    Nat.le_trans a.supportFloor_le_orderFloor
      (Nat.le_trans (fl Q w) (Witness.order_le_supportSize w))
  have bottom : (P.excessBound : ℤ) ≤ exc (J G) :=
    Int.le_trans (each Q w) (exc_le b.free w)
  exact ⟨b, fl, size, top, rank, each, bottom, internal_even G,
    fun h => a.transfer b.free b.cap b.bad fl h,
    span,
    fun e => a.skipMiddle b.free b.cap b.bad rank e (span (by omega))⟩

/-- Parametric generalization of `Erdos151.Order67.Master.fixed_facts`.

The `Fixed` high-count lower bound supplies the general order-floor
obligation stored in `Local.fixedFloor`. -/
theorem fixed_facts {n : ℕ} {G : SimpleGraph (Fin n)} {P : FactsParams n}
    (a : Local P) (b : Fixed G P) : Facts G P :=
  facts a b.toBad (a.fixedFloor b.free b.cap b.low)

/-- Exact order-67 specialization of the generalized `facts` theorem. -/
theorem facts_at_67 {G : SimpleGraph (Fin 67)}
    (a : Local factsParams67) (b : Bad G)
    (fl : OrderFloor G 27) : Facts G factsParams67 := by
  apply facts a b
  simpa [factsParams67] using fl

/-- Exact order-67 specialization of the generalized `fixed_facts` theorem. -/
theorem fixed_facts_at_67 {G : SimpleGraph (Fin 67)}
    (a : Local factsParams67) (b : Fixed G factsParams67) :
    Facts G factsParams67 :=
  fixed_facts a b

/-- The `Fixed` high-count bounds at order 67 are exactly `26` and `32`
when `H 67 = 14`. -/
theorem Fixed.low_at_67 {G : SimpleGraph (Fin 67)} (b : Fixed G factsParams67)
    (hH : Erdos151.H 67 = 14) : 26 ≤ graphHighCount G := by
  have := b.low
  unfold highCountThreshold safeSetCap at this
  omega

/-- The `Fixed` high bound at order 67 is exactly `highCount ≤ 32`. -/
theorem Fixed.high_at_67 {G : SimpleGraph (Fin 67)} (b : Fixed G factsParams67)
    (hH : Erdos151.H 67 = 14) : graphHighCount G ≤ 32 := by
  have := b.high
  unfold highCountThreshold safeSetCap at this
  omega

/- ## Retained links on an arbitrary order -/

/-- Link minimum-degree delta, identical to `LowerPrices.linkDelta`. -/
def linkDelta (h k : ℕ) : ℕ :=
  if h = 0 then 0 else (h - 2) / k + 1

/-- Basic link edge floor, identical to `LowerPrices.basicFloor`. -/
def basicFloor (h k : ℕ) : ℕ :=
  let delta := linkDelta h k
  max (max ((h * delta + 1) / 2) (k * delta))
    (min ((3 * h + 1) / 2) (h - 1 + (h - 2 - k) ^ 2))

/-- Link edge floor, identical to `LowerPrices.linkFloor`. -/
def linkFloor (h k : ℕ) : ℕ :=
  let m := basicFloor h k
  if k + 3 ≤ h then
    let moment := (h * (h - 1 + 3 * k) + 2 * (k + 3) - 1) / (2 * (k + 3))
    max m (min (max (max ((3 * h + 1) / 2) (3 * k)) moment)
      (2 * h - 5 + (h - 3 - k) ^ 2))
  else m

/-- Number of unordered edges, computed as half the degree sum. -/
noncomputable def edgeCount {n : ℕ} (F : SimpleGraph (Fin n)) : ℕ :=
  (∑ v : Fin n, graphDegree F v) / 2

/-- Generic saturated link completion, mirroring `LowerPrices.Saturated`. -/
structure Saturated {n : ℕ} (F : SimpleGraph (Fin n))
    (S I : Fin n → Prop) : Prop where
  inside : ∀ ⦃x y : Fin n⦄, F.Adj x y → S x
  free : ∀ x y z : Fin n, ¬ graphTri F x y z
  diameter : ∀ ⦃x y : Fin n⦄, S x → S y → x ≠ y → ¬ F.Adj x y →
    ∃ w : Fin n, F.Adj x w ∧ F.Adj y w
  mate : ∀ x : Fin n, S x → ∃ y : Fin n, F.Adj x y
  sub : ∀ x : Fin n, I x → S x
  ind : ∀ ⦃x y : Fin n⦄, I x → I y → ¬ F.Adj x y
  cap : ∀ x : Fin n, graphDegree F x ≤ gcount I

/-- Retained independent subset of the marked neighbourhood of `x`. -/
def Retains {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n) (k : ℕ) : Prop :=
  ∃ I : Fin n → Prop, gcount I = k ∧
    (∀ y : Fin n, I y → (markedGraph G).Adj x y) ∧
    ∀ ⦃i j : Fin n⦄, I i → I j → ¬ G.Adj i j

/-- Generic link completion assignment, mirroring `LowerPrices.Links`. -/
structure Links {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n → ℕ) where
  F : Fin n → SimpleGraph (Fin n)
  onLink : ∀ y x z : Fin n, (F y).Adj x z → (markedGraph G).Adj y x
  extendsLink : ∀ y x z : Fin n,
    G.Adj y x → G.Adj y z → G.Adj x z → (F y).Adj x z
  free : ∀ y x z w : Fin n, ¬ graphTri (F y) x z w
  minDegree : ∀ y x : Fin n, (markedGraph G).Adj y x →
    linkDelta (graphDegree (markedGraph G) y) (r y) ≤ graphDegree (F y) x
  maxDegree : ∀ y x : Fin n, (markedGraph G).Adj y x →
    graphDegree (F y) x ≤ r y
  floor : ∀ y : Fin n,
    linkFloor (graphDegree (markedGraph G) y) (r y) ≤ edgeCount (F y)

namespace Links

variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n → ℕ} (L : Links G r)

/-- Unit surplus delivered by donor `x` to recipient `y`. -/
noncomputable def units (x y : Fin n) : ℕ :=
  if (markedGraph G).Adj y x then
    graphDegree (markedGraph G) y - 1 - graphDegree (L.F y) x
  else 0

/-- Signed version of `units`. -/
noncomputable def u (x y : Fin n) : ℤ := L.units x y

theorem nonneg (x y : Fin n) : 0 ≤ L.u x y :=
  Int.natCast_nonneg _

theorem off {x y : Fin n} (e : ¬ (markedGraph G).Adj x y) : L.u x y = 0 := by
  simp [u, units, show ¬ (markedGraph G).Adj y x from
    fun h => e ((markedGraph G).adj_symm h)]

/-- Contribution of a link assignment to the row of `v`. -/
noncomputable def income (v : Fin n) : ℤ :=
  ∑ x : Fin n, L.u v x

end Links

/-- A single retained link assignment used throughout a price comparison. -/
structure Retained {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n → ℕ}
    (L : Links G r) : Prop where
  retains : ∀ v : Fin n, Retains G v (r v)
  saturated : ∀ v : Fin n, ∃ I : Fin n → Prop,
    gcount I = r v ∧ Saturated (L.F v) ((markedGraph G).Adj v) I

/-- The retained assignment bounds the link size by the marked degree: this is
the general form of the retained-cardinality consequence used at order 67. -/
theorem Retained.retains_le_markedDegree {n : ℕ} {G : SimpleGraph (Fin n)}
    {r : Fin n → ℕ} {L : Links G r} (ret : Retained L) (v : Fin n) :
    r v ≤ graphDegree (markedGraph G) v := by
  obtain ⟨I, hI, sub, _⟩ := ret.retains v
  rw [← hI]
  unfold graphDegree gcount graphSupport
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact sub x hx

/- ## Contact rows on the completed graph -/

/-- Generalized contact-row sources.  The fields corresponding to the
order-67 local contact inputs are packaged on the parametric graph-contact
objects of `GeneralContactEstimates`.  In particular, `local_price` is
exactly the row inequality consumed by `ContactFloorFuelCertificate`, and
`cap` gives the degree cap through the safe-neighbourhood theorem. -/
structure ContactSources (n : ℕ) (G : SimpleGraph (Fin n))
    (r : Fin n → ℕ) where
  active : Fin n → Prop
  /-- The contact-row support is the union of all witness supports. -/
  active_eq : active = Erdos151.GeneralLower.active G
  charge : Fin n → Fin n → ℤ
  cap : graphCap G (degreeCap n)
  active_marked_ge_eight : ∀ v : Fin n, active v → 8 ≤ graphMarkedDegree G v
  local_price : ∀ x : Fin n,
    (contactCoeffX n : ℤ) * graphPureExcess G active x +
        (contactCoeffD n : ℤ) * graphContactDebtAt G active x ≤
      (graphContactFloorSum G x + graphContactFuelSum G x) +
        ∑ y : Fin n, if graphBare G x y then charge x y else 0
  charge_antisymm : ∀ x y : Fin n, charge x y + charge y x ≤ 0
  total_budget :
    (∑ x : Fin n, (graphContactFloorSum G x + graphContactFuelSum G x)) ≤
      (contactRhs n : ℤ)

namespace ContactSources

variable {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n → ℕ}

/-- The source support agrees with the witness union. -/
theorem active_eq_active (src : ContactSources n G r) :
    src.active = Erdos151.GeneralLower.active G :=
  src.active_eq

/-- Membership in the source support is membership in the witness union. -/
theorem active_iff (src : ContactSources n G r) (v : Fin n) :
    src.active v ↔ Erdos151.GeneralLower.active G v := by
  rw [src.active_eq]

/-- Pure-excess sums agree with the witness-union support. -/
theorem pureExcess_sum_congr (src : ContactSources n G r) :
    (∑ v : Fin n, graphPureExcess G src.active v) =
      ∑ v : Fin n, graphPureExcess G (Erdos151.GeneralLower.active G) v := by
  apply Finset.sum_congr rfl
  intro v _
  rw [src.active_eq]

/-- Contact-debt sums agree with the witness-union support. -/
theorem contactDebt_sum_congr (src : ContactSources n G r) :
    (∑ v : Fin n, graphContactDebtAt G src.active v) =
      ∑ v : Fin n,
        graphContactDebtAt G (Erdos151.GeneralLower.active G) v := by
  apply Finset.sum_congr rfl
  intro v _
  rw [src.active_eq]

end ContactSources

/-- Any existing graph contact construction datum supplies a
`ContactSources` package. -/
noncomputable def ContactSources.ofConstruction {n : ℕ}
    {G : SimpleGraph (Fin n)} {r : Fin n → ℕ}
    (data : GraphContactConstruction G)
    (hactive : data.active = Erdos151.GeneralLower.active G) :
    ContactSources n G r where
  active := data.active
  active_eq := hactive
  charge := data.charge
  cap := data.cap
  active_marked_ge_eight := data.active_marked_ge_eight
  local_price := data.local_price
  charge_antisymm := data.charge_antisymm
  total_budget := data.total_budget

/-- The separated residual package also supplies `ContactSources` when its
support agrees with the witness union. -/
noncomputable def ContactSources.ofResiduals {n : ℕ}
    {G : SimpleGraph (Fin n)} {r : Fin n → ℕ}
    (data : GraphContactResiduals G)
    (hactive : data.active = Erdos151.GeneralLower.active G) :
    ContactSources n G r :=
  ContactSources.ofConstruction data.toConstruction hactive

/-- General contact inputs for a link assignment `L`: the link retention
condition is paired with the completed-graph contact-row sources. -/
structure ContactInputs {n : ℕ} {G : SimpleGraph (Fin n)}
    {r : Fin n → ℕ} (L : Links G r) extends ContactSources n G r where
  retention : ∀ v : Fin n, Retains G v (r v)

/-- Package retained links and contact-row sources into `ContactInputs`. -/
def contact_inputs {n : ℕ} {G : SimpleGraph (Fin n)} (_h4 : G.CliqueFree 4)
    (_done : Complete G) {r : Fin n → ℕ} {L : Links G r} (ret : Retained L)
    (src : ContactSources n G r) : ContactInputs L :=
  ⟨src, ret.retains⟩

/-- A `ContactInputs` package produces the parametric floor/fuel certificate
used by `GeneralContactEstimates`.  The degree cap is derived from the
safe-set cap and `K₄`-freeness, and the floor/fuel rows are the actual graph
contact sums. -/
noncomputable def ContactInputs.toContactFloorFuelCertificate {n : ℕ}
    {G : SimpleGraph (Fin n)} {r : Fin n → ℕ} {L : Links G r}
    (h4 : G.CliqueFree 4) (inp : ContactInputs L) :
    ContactFloorFuelCertificate G where
  active := Erdos151.GeneralLower.active G
  degree_le_cap := fun v => graphDegree_le_of_cap h4 inp.cap v
  active_marked_ge_eight := fun v hv =>
    inp.active_marked_ge_eight v (by rwa [inp.active_eq])
  charge := inp.charge
  floor := graphContactFloorSum G
  fuel := graphContactFuelSum G
  floor_le_contactFloorSum := fun _ => le_rfl
  fuel_le_contactFuelSum := fun _ => le_rfl
  local_price := fun x => by
    have h := inp.local_price x
    rwa [inp.active_eq] at h
  charge_antisymm := inp.charge_antisymm
  total_budget := inp.total_budget

/-- The retained link assignment on a completed graph pays every contact row:
it yields a `ContactFloorFuelCertificate`. -/
noncomputable def contact_inputs_certificate {n : ℕ}
    {G : SimpleGraph (Fin n)} (h4 : G.CliqueFree 4) (done : Complete G)
    {r : Fin n → ℕ} {L : Links G r} (ret : Retained L)
    (src : ContactSources n G r) : ContactFloorFuelCertificate G :=
  (contact_inputs h4 done ret src).toContactFloorFuelCertificate h4

/-- General contact estimate obtained from retained contact inputs, using the
already-parametric `GeneralContactEstimates.contact_inequality_of_floor_fuel`. -/
theorem contact_inputs_inequality {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 67 ≤ n) (h4 : G.CliqueFree 4) (done : Complete G)
    {r : Fin n → ℕ} {L : Links G r} (ret : Retained L)
    (src : ContactSources n G r) :
    (contactCoeffX n : ℤ) *
        (∑ v : Fin n, graphPureExcess G (Erdos151.GeneralLower.active G) v) +
      (contactCoeffD n : ℤ) *
        (∑ v : Fin n,
          graphContactDebtAt G (Erdos151.GeneralLower.active G) v) ≤
      (contactRhs n : ℤ) := by
  have h := contact_inequality_of_floor_fuel G hn h4
    ((contact_inputs h4 done ret src).toContactFloorFuelCertificate h4)
  simpa only [contact_inputs, ContactInputs.toContactFloorFuelCertificate] using h

/-- Exact order-67 specialization of the contact-inputs estimate when
`H 67 = 14`, on the witness-union support. -/
theorem contact_inputs_inequality_at_67 (hH : Erdos151.H 67 = 14)
    {G : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4) (done : Complete G) {r : Fin 67 → ℕ} {L : Links G r}
    (ret : Retained L) (src : ContactSources 67 G r) :
    26 * (∑ v : Fin 67,
        graphPureExcess G (Erdos151.GeneralLower.active G) v) +
      17 * (∑ v : Fin 67,
        graphContactDebtAt G (Erdos151.GeneralLower.active G) v) ≤ 2856 := by
  have h := contact_inputs_inequality (G := G) (by decide) h4 done ret src
  have hC := Erdos151.GeneralContactEstimates.safeSetCap_at_67 hH
  simpa [contactCoeffX, contactCoeffD, contactRhs, hC] using h

/-- Exact order-67 contact coefficients used by
`contact_inputs_inequality_at_67` when `H 67 = 14`. -/
theorem contact_inputs_coefficients_at_67 (hH : Erdos151.H 67 = 14) :
    contactCoeffX 67 = 26 ∧ contactCoeffD 67 = 17 ∧ contactRhs 67 = 2856 := by
  have h := Erdos151.GeneralContactEstimates.constants_at_67 hH
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/- ## High-count exclusion endpoint -/

/-- Conclusion of the parametric allowance bound, mirroring the statement
proved in `GeneralAllowance.allowance_bound`. -/
def AllowanceBound (certifiedFloor : ℕ → ℕ → ℕ) (n : ℕ) (k : ℕ) (g : ℤ) : Prop :=
  7 * (Erdos151.GeneralAllowance.massConstant n -
          4 * (certifiedFloor (Erdos151.GeneralAllowance.safeCap n)
            (n - (k + 1)) : ℤ)
          - Erdos151.GeneralAllowance.payPerDeletion n * ((k : ℤ) + 1)
          + 2 * Erdos151.GeneralAllowance.allowance n k g) ≤
      3 * ((Erdos151.GeneralAllowance.activeBase n : ℤ) + (k : ℤ)) +
        Erdos151.GeneralAllowance.widthScale n *
          (Erdos151.GeneralAllowance.deletionDepthBase n + 8 * (k : ℤ)) +
        7 * g -
        (if k < Erdos151.GeneralAllowance.maxDeletionDepth n then Erdos151.GeneralAllowance.cutoffHigh n
          else Erdos151.GeneralAllowance.cutoffLow n)

/-- The proved parametric allowance bound, re-exported with its conclusion
packaged as `AllowanceBound`, for any certified comparison floor. -/
theorem allowanceBound {certifiedFloor : ℕ → ℕ → ℕ}
    (hfloor : Erdos151.GeneralAllowance.CertifiedFloor certifiedFloor)
    (n : ℕ) (hn : 67 ≤ n)
    (hC : 13 ≤ Erdos151.GeneralContactEstimates.safeSetCap n)
    (k : ℕ) (g : ℤ)
    (hk : k ≤ Erdos151.GeneralAllowance.maxDeletionDepth n)
    (lo : 0 ≤ g) (hi : g ≤ Erdos151.GeneralAllowance.maxDebt n) :
    AllowanceBound certifiedFloor n k g :=
  Erdos151.GeneralAllowance.allowance_bound hfloor n hn hC k g hk lo hi

/-- A completed link assignment together with the retained data and the
completed-graph contact sources.  This is the general counterpart of the
`completedLinks` plus `contact_inputs` package used throughout the order-67
`through29`--`through32` arguments. -/
structure Completed {n : ℕ} (G : SimpleGraph (Fin n)) where
  r : Fin n → ℕ
  L : Links G r
  ret : Retained L
  src : ContactSources n G r

/-- Data common to every high-count exclusion stage: the derived `Facts`,
the endpoint structural conditions, the retained contact inputs, and the
parametric contact and allowance estimates. -/
structure StageData {n : ℕ} {G : SimpleGraph (Fin n)} {P : FactsParams n}
    {r : Fin n → ℕ} (L : Links G r) where
  facts : Facts G P
  stop : NoSigning G
  done : Complete G
  contact : ContactInputs L
  contact_estimate : ∀ (_hn : 67 ≤ n),
    (contactCoeffX n : ℤ) *
        (∑ v : Fin n, graphPureExcess G (Erdos151.GeneralLower.active G) v) +
      (contactCoeffD n : ℤ) *
        (∑ v : Fin n,
          graphContactDebtAt G (Erdos151.GeneralLower.active G) v) ≤
      (contactRhs n : ℤ)
  allowance_estimate : ∀ (_hn : 67 ≤ n),
    (_hC : 13 ≤ Erdos151.GeneralContactEstimates.safeSetCap n) →
    ∀ (certifiedFloor : ℕ → ℕ → ℕ),
    Erdos151.GeneralAllowance.CertifiedFloor certifiedFloor →
    ∀ (k : ℕ) (g : ℤ),
    k ≤ Erdos151.GeneralAllowance.maxDeletionDepth n → 0 ≤ g →
    g ≤ Erdos151.GeneralAllowance.maxDebt n →
      AllowanceBound certifiedFloor n k g

/-- Build the common stage data from completed links and contact sources. -/
noncomputable def stageData {n : ℕ} {G : SimpleGraph (Fin n)} {P : FactsParams n}
    {r : Fin n → ℕ} {L : Links G r} (f : Facts G P) (stop : NoSigning G)
    (done : Complete G) (ret : Retained L) (src : ContactSources n G r) :
    StageData (P := P) L where
  facts := f
  stop := stop
  done := done
  contact := contact_inputs f.free done ret src
  contact_estimate := fun hn =>
    contact_inputs_inequality hn f.free done ret src
  allowance_estimate := fun hn hC _certifiedFloor hfloor k g hk lo hi =>
    allowanceBound hfloor n hn hC k g hk lo hi

/-- Parametric reduced endpoint.

A completed, noncolourable, capped, no-signing host whose high count is at
most `highCountThreshold n - 8` is impossible.  At order 67 with
`H 67 = 14`, `highCountThreshold 67 = 33`, so this is exactly the order-67
`ReducedEndpoint` bound `highCount ≤ 25` from `Master/Endpoint.lean`. -/
def ReducedEndpoint (n : ℕ) : Prop :=
  ∀ {G : SimpleGraph (Fin n)}, Bad G → NoSigning G → Complete G →
    graphHighCount G ≤ highCountThreshold n - 8 → False

/-- Endpoint obligations of a structured lower hypothesis, excluding the
order-67 comparison-floor compatibility data.

The comparison-floor data and the argument exclusions are kept as explicit
fields; every exclusion receives the parametric `Facts`, contact inputs,
contact estimate, and allowance estimate through `StageData`. -/
structure Endpoints {n : ℕ} (P : FactsParams n) : Prop where
  hn : 67 ≤ n
  /-- Reduced endpoint: completed hosts below the threshold window are excluded. -/
  endpoint : ReducedEndpoint n
  completed : ∀ {G : SimpleGraph (Fin n)}, G.CliqueFree 4 →
    graphCap G (degreeCap n) → Complete G → Nonempty (Completed G)
  exclude26 : ∀ {G : SimpleGraph (Fin n)} {r : Fin n → ℕ} {L : Links G r},
    StageData (P := P) L → graphHighCount G = highCountThreshold n - 7 → False
  exclude27 : ∀ {G : SimpleGraph (Fin n)} {r : Fin n → ℕ} {L : Links G r},
    StageData (P := P) L → graphHighCount G = highCountThreshold n - 6 → False
  exclude28 : ∀ {G : SimpleGraph (Fin n)} {r : Fin n → ℕ} {L : Links G r},
    StageData (P := P) L → graphHighCount G = highCountThreshold n - 5 → False
  exclude29 : ∀ {G : SimpleGraph (Fin n)} {r : Fin n → ℕ} {L : Links G r},
    StageData (P := P) L → graphHighCount G = highCountThreshold n - 4 → False
  exclude30 : ∀ {G : SimpleGraph (Fin n)} {r : Fin n → ℕ} {L : Links G r},
    StageData (P := P) L → graphHighCount G = highCountThreshold n - 3 → False
  exclude31 : ∀ {G : SimpleGraph (Fin n)} {r : Fin n → ℕ} {L : Links G r},
    StageData (P := P) L → graphHighCount G = highCountThreshold n - 2 → False
  exclude32 : ∀ {G : SimpleGraph (Fin n)} {r : Fin n → ℕ} {L : Links G r},
    StageData (P := P) L → graphHighCount G = highCountThreshold n - 1 → False
  /-- Dispatch exclusion at the lower high-count endpoint `h = highCountThreshold n`,
  i.e. `33` at order 67 when `H 67 = 14`. -/
  excludeHigh0 : ∀ {G : SimpleGraph (Fin n)} {r : Fin n → ℕ} {L : Links G r},
    StageData (P := P) L → OrderFloor G (P.orderFloor + 1) →
    graphHighCount G = highCountThreshold n → False
  /-- Dispatch exclusion at `h + 1`, i.e. `34` at order 67. -/
  excludeHigh1 : ∀ {G : SimpleGraph (Fin n)} {r : Fin n → ℕ} {L : Links G r},
    StageData (P := P) L → OrderFloor G (P.orderFloor + 1) →
    graphHighCount G = highCountThreshold n + 1 → False
  /-- Dispatch exclusion at `h + 2`, i.e. `35` at order 67. -/
  excludeHigh2 : ∀ {G : SimpleGraph (Fin n)} {r : Fin n → ℕ} {L : Links G r},
    StageData (P := P) L → OrderFloor G (P.orderFloor + 1) →
    graphHighCount G = highCountThreshold n + 2 → False
  /-- Dispatch exclusion at `h + 3`, i.e. `36` at order 67. -/
  excludeHigh3 : ∀ {G : SimpleGraph (Fin n)} {r : Fin n → ℕ} {L : Links G r},
    StageData (P := P) L → OrderFloor G (P.orderFloor + 1) →
    graphHighCount G = highCountThreshold n + 3 → False
  /-- Dispatch exclusion at `h + 4`, i.e. `37` at order 67. -/
  excludeHigh4 : ∀ {G : SimpleGraph (Fin n)} {r : Fin n → ℕ} {L : Links G r},
    StageData (P := P) L → OrderFloor G (P.orderFloor + 1) →
    graphHighCount G = highCountThreshold n + 4 → False
  /-- Dispatch exclusion at `h + 5`, i.e. `38` at order 67. -/
  excludeHigh5 : ∀ {G : SimpleGraph (Fin n)} {r : Fin n → ℕ} {L : Links G r},
    StageData (P := P) L → OrderFloor G (P.orderFloor + 1) →
    graphHighCount G = highCountThreshold n + 5 → False
  /-- Dispatch exclusion at `h + 6`, i.e. `39` at order 67. -/
  excludeHigh6 : ∀ {G : SimpleGraph (Fin n)} {r : Fin n → ℕ} {L : Links G r},
    StageData (P := P) L → OrderFloor G (P.orderFloor + 1) →
    graphHighCount G = highCountThreshold n + 6 → False

/-- Parametric counterpart of the order-67 `Lower` hypothesis together with
the order-67 comparison-floor interface exposed through `order67Floors`.

At ambient order `67` the field `order67Floors` records the `FloorSeeds`
component of `Erdos151.Order67.Master.Lower`; at other orders it is vacuous.
The endpoint fields remain explicit, conditional obligations. -/
structure LowerWithParams {n : ℕ} (P : FactsParams n) : Prop
    extends Endpoints P where
  order67Floors : n = 67 → Erdos151.Order67.Master.FloorSeeds

/-- Add comparison-floor data to a package of endpoint obligations. -/
theorem Endpoints.withFloors {n : ℕ} {P : FactsParams n}
    (e : Endpoints P) (floors : n = 67 → Erdos151.Order67.Master.FloorSeeds) :
    LowerWithParams P where
  toEndpoints := e
  order67Floors := floors

/-- Structured lower hypothesis indexed by the ambient order `n`. -/
abbrev Lower (n : ℕ) : Prop := LowerWithParams (defaultParams n)

section Through

variable {n : ℕ} {G : SimpleGraph (Fin n)} {P : FactsParams n}

/-- Build the completed link assignment and common stage data for a
`Fixed` host. -/
private noncomputable def fixedStage (a : Local P) (l : LowerWithParams P) (b : Fixed G P) :
    Σ r : Fin n → ℕ, Σ L : Links G r, StageData (P := P) L := by
  let d : Completed G := Classical.choice (l.completed b.free b.cap b.done)
  exact ⟨d.r, d.L,
    stageData (fixed_facts a b) b.stop b.done d.ret d.src⟩

/-- Order-67 `price26` branch: a fixed host at the lower boundary of the high
interval is impossible. -/
theorem through26 (a : Local P) (l : LowerWithParams P) (b : Fixed G P)
    (hi : graphHighCount G ≤ highCountThreshold n - 7) : False := by
  have hlo := b.low
  have eq : graphHighCount G = highCountThreshold n - 7 := by omega
  obtain ⟨_, _, sd⟩ := fixedStage a l b
  exact l.exclude26 sd eq

/-- Order-67 `pair26_27` / high-count-twenty-seven branch. -/
theorem through27 (a : Local P) (l : LowerWithParams P) (b : Fixed G P)
    (hi : graphHighCount G ≤ highCountThreshold n - 6) : False := by
  by_cases h26 : graphHighCount G ≤ highCountThreshold n - 7
  · exact through26 a l b h26
  have eq : graphHighCount G = highCountThreshold n - 6 := by omega
  obtain ⟨_, _, sd⟩ := fixedStage a l b
  exact l.exclude27 sd eq

/-- The paired endpoint theorem, mirroring `Erdos151.Order67.Master.pair26_27`. -/
theorem pair26_27 (a : Local P) (l : LowerWithParams P) (b : Fixed G P)
    (top : graphHighCount G ≤ highCountThreshold n - 6) : False :=
  through27 a l b top

/-- Order-67 `exclude28` stage. -/
theorem through28 (a : Local P) (l : LowerWithParams P) (b : Fixed G P)
    (hi : graphHighCount G ≤ highCountThreshold n - 5) : False := by
  by_cases h27 : graphHighCount G ≤ highCountThreshold n - 6
  · exact through27 a l b h27
  have eq : graphHighCount G = highCountThreshold n - 5 := by omega
  obtain ⟨_, _, sd⟩ := fixedStage a l b
  exact l.exclude28 sd eq

/-- Order-67 `through29`, covering high counts `≤ highCountThreshold n - 4`. -/
theorem through29 (a : Local P) (l : LowerWithParams P) (b : Fixed G P)
    (hi : graphHighCount G ≤ highCountThreshold n - 4) : False := by
  by_cases h28 : graphHighCount G ≤ highCountThreshold n - 5
  · exact through28 a l b h28
  have eq : graphHighCount G = highCountThreshold n - 4 := by omega
  obtain ⟨_, _, sd⟩ := fixedStage a l b
  exact l.exclude29 sd eq

/-- Order-67 `through30`, covering high counts `≤ highCountThreshold n - 3`. -/
theorem through30 (a : Local P) (l : LowerWithParams P) (b : Fixed G P)
    (hi : graphHighCount G ≤ highCountThreshold n - 3) : False := by
  by_cases h29 : graphHighCount G ≤ highCountThreshold n - 4
  · exact through29 a l b h29
  have eq : graphHighCount G = highCountThreshold n - 3 := by omega
  obtain ⟨_, _, sd⟩ := fixedStage a l b
  exact l.exclude30 sd eq

/-- Order-67 `through31`, covering high counts `≤ highCountThreshold n - 2`. -/
theorem through31 (a : Local P) (l : LowerWithParams P) (b : Fixed G P)
    (hi : graphHighCount G ≤ highCountThreshold n - 2) : False := by
  by_cases h30 : graphHighCount G ≤ highCountThreshold n - 3
  · exact through30 a l b h30
  have eq : graphHighCount G = highCountThreshold n - 2 := by omega
  obtain ⟨_, _, sd⟩ := fixedStage a l b
  exact l.exclude31 sd eq

/-- Order-67 `through32`: every `Fixed` host is impossible. -/
theorem through32 (a : Local P) (l : LowerWithParams P) (b : Fixed G P) : False := by
  by_cases h31 : graphHighCount G ≤ highCountThreshold n - 2
  · exact through31 a l b h31
  have hhigh := b.high
  have eq : graphHighCount G = highCountThreshold n - 1 := by omega
  obtain ⟨_, _, sd⟩ := fixedStage a l b
  exact l.exclude32 sd eq

/-- Order-67 `fixed`: the three hypotheses `Local`, `Lower`, and `Fixed`
already contradict one another. -/
theorem fixed (a : Local P) (l : LowerWithParams P) (b : Fixed G P) : False :=
  through32 a l b

/-- Order-67 `lower33`: a `Bad` host with at least `highCountThreshold n - 7`
highs has at least `highCountThreshold n` highs (at order 67, `26` gives `33`
when `H 67 = 14`). -/
theorem lower33 (a : Local P) (l : LowerWithParams P)
    (b : Bad G) (stop : NoSigning G) (done : Complete G)
    (lo : highCountThreshold n - 7 ≤ graphHighCount G) :
    highCountThreshold n ≤ graphHighCount G := by
  by_contra h
  have hi : graphHighCount G ≤ highCountThreshold n - 1 := by omega
  exact fixed a l ⟨b, stop, done, lo, hi⟩

end Through

/-- Exact order-67 thresholds for all seven endpoint stages when
`H 67 = 14`. -/
theorem through_thresholds_at_67 (hH : Erdos151.H 67 = 14) :
    factsParams67.orderFloor - 1 = 26 ∧
      factsParams67.orderFloor = 27 ∧
      factsParams67.supportFloor + 1 = 28 ∧
      factsParams67.supportFloor + 2 = 29 ∧
      factsParams67.supportFloor + 3 = 30 ∧
      factsParams67.supportFloor + 4 = 31 ∧
      factsParams67.supportFloor + 5 = 32 ∧
      factsParams67.supportFloor + 6 = 33 ∧
      highCountThreshold 67 - 7 = 26 ∧
      highCountThreshold 67 - 6 = 27 ∧
      highCountThreshold 67 - 5 = 28 ∧
      highCountThreshold 67 - 4 = 29 ∧
      highCountThreshold 67 - 3 = 30 ∧
      highCountThreshold 67 - 2 = 31 ∧
      highCountThreshold 67 - 1 = 32 ∧
      highCountThreshold 67 = 33 := by
  repeat' constructor
  all_goals first
    | decide
    | (unfold highCountThreshold safeSetCap; omega)

/-- Exact order-67 specialization of `through32`. -/
theorem through32_at_67 {G : SimpleGraph (Fin 67)}
    (a : Local factsParams67) (l : Lower 67)
    (b : Fixed G factsParams67) : False :=
  through32 a l b

/-- Exact order-67 specialization of `fixed`. -/
theorem fixed_at_67 {G : SimpleGraph (Fin 67)}
    (a : Local factsParams67) (l : Lower 67)
    (b : Fixed G factsParams67) : False :=
  fixed a l b

/-- Exact order-67 specialization of `lower33`: when `H 67 = 14`, at least
26 highs gives at least 33 highs. -/
theorem lower33_at_67 {G : SimpleGraph (Fin 67)}
    (a : Local factsParams67) (l : Lower 67)
    (b : Bad G) (stop : NoSigning G) (done : Complete G)
    (hH : Erdos151.H 67 = 14)
    (lo : 26 ≤ graphHighCount G) :
    33 ≤ graphHighCount G := by
  have h74 : highCountThreshold 67 - 7 = 26 := by
    unfold highCountThreshold safeSetCap
    omega
  have h33 : highCountThreshold 67 = 33 := by
    unfold highCountThreshold safeSetCap
    omega
  have hlo : highCountThreshold 67 - 7 ≤ graphHighCount G := by omega
  have h := lower33 a l b stop done hlo
  omega

end Erdos151.GeneralLower
