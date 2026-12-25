import Order85Feasibility
import GeneralColourability
import GeneralContactEstimates
import GeneralAllowance
import order67_lean.master.FloorSeeds
import order67_lean.witness.Core
import order67_lean.reduction.Presentation
import order67_lean.witness.Restriction
import order67_lean.lowerprices.Interface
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
  contact estimate and the graph-realised same-walk payment interface are
  carried into every stage;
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
theorem orderCount_eq_gcount {n : ℕ} (P : Fin n → Prop) :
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

namespace CriticalCut

open Erdos151.Order67
open Erdos151.Order67.WitnessCore (support)
open Erdos151.Order67.Reduction
open scoped Classical
variable {n : ℕ} {Q : Graph (Fin n)}

private def conflicts (Q : Graph (Fin n)) : Graph (Fin n × Fin n) where
  adj a b := (a.1 = b.1 ∧ Q.adj a.2 b.2) ∨ (a.2 = b.2 ∧ Q.adj a.1 b.1)
  symm := fun e => e.imp (fun h => ⟨h.1.symm,Q.symm h.2⟩) (fun h => ⟨h.1.symm,Q.symm h.2⟩)
  loopless := fun _ e => e.elim (fun h => Q.loopless _ h.2) (fun h => Q.loopless _ h.2)

private theorem conflict_free (k : K4Free Q) (a b c : Fin n × Fin n)
    (ha : Q.adj a.1 a.2) (hb : Q.adj b.1 b.2) (hc : Q.adj c.1 c.2) :
    ¬ Tri (conflicts Q) a b c := by
  obtain ⟨x,y⟩ := a
  obtain ⟨u,v⟩ := b
  obtain ⟨r,s⟩ := c
  intro t
  simp only [conflicts,Tri] at t ha hb hc
  rcases t with ⟨⟨rfl,e⟩ | ⟨rfl,e⟩,⟨rfl,f⟩ | ⟨rfl,f⟩,⟨g,h⟩ | ⟨g,h⟩⟩
  · exact k x y v s ha hb hc ⟨e,f,h⟩
  · exact Q.loopless _ h
  · exact Q.loopless _ (g ▸ f)
  · exact Q.loopless _ (g ▸ e)
  · exact Q.loopless _ (g ▸ e)
  · exact Q.loopless _ (g ▸ f)
  · exact Q.loopless _ h
  · exact k y x u r (Q.symm ha) (Q.symm hb) (Q.symm hc) ⟨e,f,h⟩

noncomputable def crossEdges (Q : Graph (Fin n)) (S : Fin n → Prop) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun a => S a.1 ∧ ¬ S a.2 ∧ Q.adj a.1 a.2

private noncomputable def crossList (Q : Graph (Fin n)) (S : Fin n → Prop) :=
  (crossEdges Q S).toList

private theorem cross_mem {S : Fin n → Prop} {a : Fin n × Fin n} :
    a ∈ crossList Q S ↔ S a.1 ∧ ¬ S a.2 ∧ Q.adj a.1 a.2 := by
  simp [crossList, crossEdges]

private theorem orient_conflicts {α : Type} {C : Graph α} (f : α → α → Bool)
    (sym : ∀ a b, f a b = f b a) (split : WitnessCore.Split C (fun _ => True)) :
    ∃ b : α → Bool, ∀ x y, C.adj x y → ¬ (b x = f x y ∧ f x y = b y) := by
  obtain ⟨b,one⟩ := split
  by_cases bad : ∃ i j, C.adj i j ∧ b i = f i j ∧ f i j = b j
  · obtain ⟨i,j,ij,p,q⟩ := bad
    refine ⟨fun a => !(b a),?_⟩
    rintro x y xy ⟨u,v⟩
    have h : b x = b y := by simpa using u.trans v
    rcases one trivial trivial xy h trivial trivial ij (p.trans q) with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have ne := u.trans p.symm
      cases e : b x <;> simp [e] at ne
    · have ne := u.trans ((sym x y).trans q)
      cases e : b x <;> simp [e] at ne
  · exact ⟨b,fun x y e h => bad ⟨x,y,e,h⟩⟩

private theorem paint_cut (k : K4Free Q) (S : Fin n → Prop)
    (small : (crossEdges Q S).card < 8)
    (f : (Fin n × Fin n) → (Fin n × Fin n) → Bool) (sym : ∀ a b, f a b = f b a) :
    ∃ b : Fin n × Fin n → Bool, ∀ a c, a ∈ crossList Q S → c ∈ crossList Q S →
      (conflicts Q).adj a c → ¬ (b a = f a c ∧ f a c = b c) := by
  let L := crossList Q S
  let C := pull (conflicts Q) L.get
  have adj (i : Fin L.length) : Q.adj (L.get i).1 (L.get i).2 :=
    (cross_mem.mp (List.get_mem L i)).2.2
  have tf : WitnessCore.TriangleFreeOn C (fun _ => True) := fun i j r _ _ _ =>
    conflict_free k _ _ _ (adj i) (adj j) (adj r)
  have seven : count (fun _ : Fin L.length => True) ≤ 7 := by
    rw [count_all]
    simpa [L, crossList] using (show (crossEdges Q S).card ≤ 7 by omega)
  obtain ⟨col,ok⟩ := orient_conflicts (fun i j => f (L.get i) (L.get j))
    (fun _ _ => sym _ _) (WitnessCore.split_of_le_seven tf seven)
  have pick : ∀ a ∈ L, ∃ i, L.get i = a := fun _ h => List.mem_iff_get.mp h
  let idx (a) (h : a ∈ L) := Classical.choose (pick a h)
  have eq (a) (h : a ∈ L) : L.get (idx a h) = a := Classical.choose_spec (pick a h)
  refine ⟨fun a => if h : a ∈ L then col (idx a h) else false,?_⟩
  intro a c ha hc
  change a ∈ L at ha
  change c ∈ L at hc
  simp only [dif_pos ha,dif_pos hc]
  have step := ok (idx a ha) (idx c hc)
  change (conflicts Q).adj (L.get (idx a ha)) (L.get (idx c hc)) → _ at step
  rw [eq a ha,eq c hc] at step
  exact step

/-- Choose good colourings on the two sides. Any mixed triangle has
two cut edges. A split of the conflict graph leaves at most one pair of
these with equal colours, and the orientation is chosen against that
pair's third edge. -/
theorem cut_eight (k : K4Free Q) (m : Erdos151.Order67.Reduction.Minimal Q) (S : Fin n → Prop)
    (left : ∃ v, support Q v ∧ S v) (right : ∃ v, support Q v ∧ ¬ S v) :
    8 ≤ (crossEdges Q S).card := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨i,⟨j,e⟩,si⟩ := left
  obtain ⟨u,⟨v,t⟩,nu⟩ := right
  obtain ⟨c,gc⟩ := m.2 (WitnessCore.restrict Q S) (fun _ _ e => e.1) (fun h => nu (h t).2.1)
  obtain ⟨d,gd⟩ := m.2 (WitnessCore.restrict Q (fun x => ¬ S x)) (fun _ _ e => e.1) (fun h => (h e).2.1 si)
  let f (a b : Fin n × Fin n) := if a.1 = b.1 then d a.2 b.2 else c a.1 b.1
  have sym : ∀ a b, f a b = f b a := by
    intro a b
    by_cases eq : a.1 = b.1
    · simp [f,eq,gd.1 a.2 b.2]
    · simp [f,eq,Ne.symm eq,gc.1 a.1 b.1]
  obtain ⟨b,ok⟩ := paint_cut k S small f sym
  let p (x y : Fin n) :=
    if S x then (if S y then c x y else b (x,y))
    else (if S y then b (y,x) else d x y)
  have leftOnly (x y z : Fin n) (sx : S x) (ny : ¬ S y) (nz : ¬ S z)
      (xy : Q.adj x y) (yz : Q.adj y z) (zx : Q.adj z x) :
      ¬ (p x y = p y z ∧ p y z = p z x) := by
    have step := ok (x,y) (x,z) (cross_mem.mpr ⟨sx,ny,xy⟩)
      (cross_mem.mpr ⟨sx,nz,Q.symm zx⟩) (.inl ⟨rfl,yz⟩)
    simpa [p,f,sx,ny,nz] using step
  have rightOnly (x y z : Fin n) (nx : ¬ S x) (sy : S y) (sz : S z)
      (xy : Q.adj x y) (yz : Q.adj y z) (zx : Q.adj z x) :
      ¬ (p x y = p y z ∧ p y z = p z x) := by
    have ne : y ≠ z := fun h => Q.loopless _ (h ▸ yz)
    have step := ok (y,x) (z,x) (cross_mem.mpr ⟨sy,nx,Q.symm xy⟩)
      (cross_mem.mpr ⟨sz,nx,zx⟩) (.inr ⟨rfl,yz⟩)
    simpa [p,f,nx,sy,sz,ne] using step
  apply m.1
  refine ⟨p,?_,?_⟩
  · intro x y
    by_cases sx : S x <;> by_cases sy : S y <;> simp [p,sx,sy,gc.1 x y,gd.1 x y]
  rintro x y z xy yz zx ⟨a,h⟩
  have r := (a.trans h).symm
  by_cases sx : S x <;> by_cases sy : S y <;> by_cases sz : S z
  · apply gc.2 x y z ⟨xy,sx,sy⟩ ⟨yz,sy,sz⟩ ⟨zx,sz,sx⟩
    exact ⟨by simpa [p,sx,sy,sz] using a,by simpa [p,sx,sy,sz] using h⟩
  · exact rightOnly z x y sz sx sy zx xy yz ⟨r,a⟩
  · exact rightOnly y z x sy sz sx yz zx xy ⟨h,r⟩
  · exact leftOnly x y z sx sy sz xy yz zx ⟨a,h⟩
  · exact rightOnly x y z sx sy sz xy yz zx ⟨a,h⟩
  · exact leftOnly y z x sy sz sx yz zx xy ⟨h,r⟩
  · exact leftOnly z x y sz sx sy zx xy yz ⟨r,a⟩
  · apply gd.2 x y z ⟨xy,sx,sy⟩ ⟨yz,sy,sz⟩ ⟨zx,sz,sx⟩
    exact ⟨by simpa [p,sx,sy,sz] using a,by simpa [p,sx,sy,sz] using h⟩

end CriticalCut

namespace PaidDeletion

open scoped Classical
open Erdos151.General
open Erdos151.GeneralAllowance
open Erdos151.GeneralContactEstimates

variable {n : ℕ} {G : SimpleGraph (Fin n)} {P : Finset (Fin n)}

def restrict (F : SimpleGraph (Fin n)) (P : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj x y := F.Adj x y ∧ x ∈ P ∧ y ∈ P
  symm.symm := fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl := fun _ h => F.irrefl h.1

def Live (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x : Fin n) : Prop :=
  ∃ Q, Witness G Q ∧ (∀ v, v ∈ Q.support → v ∈ P) ∧ x ∈ Q.support

theorem Live.mem {x : Fin n} (h : Live G P x) : x ∈ P := by
  obtain ⟨Q, w, sub, hx⟩ := h
  exact sub x hx

noncomputable def liveSet (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) :=
  P.filter (Live G P)

def bare (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj := graphBare G
  symm.symm := fun _ _ => graphBare_symm G
  loopless.irrefl := fun _ h => G.irrefl h.1

noncomputable def incidence (F : SimpleGraph (Fin n)) (x y : Fin n) : ℤ :=
  if F.Adj x y then 1 else 0

noncomputable def into (F : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x : Fin n) : ℤ :=
  ∑ y ∈ P, incidence F x y

noncomputable def mass (F : SimpleGraph (Fin n)) (P : Finset (Fin n)) : ℤ :=
  ∑ x ∈ P, into F P x

theorem into_mono (F : SimpleGraph (Fin n)) {A B : Finset (Fin n)} (h : A ⊆ B)
    (x : Fin n) : into F A x ≤ into F B x :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun y _ _ => by unfold incidence; split <;> omega)

theorem into_nonneg (F : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n) :
    0 ≤ into F A x :=
  Finset.sum_nonneg fun y _ => by unfold incidence; split <;> omega

theorem mass_erase (F : SimpleGraph (Fin n)) {x : Fin n} (hx : x ∈ P) :
    mass F P = mass F (P.erase x) + 2 * into F P x := by
  have row (y : Fin n) : into F P y = into F (P.erase x) y + incidence F y x :=
    (Finset.sum_erase_add _ _ hx).symm
  have sym (y : Fin n) : incidence F y x = incidence F x y := by
    simp only [incidence, F.adj_comm (u := y) (v := x)]
  have partition : mass F P =
      (∑ y ∈ P.erase x, into F P y) + into F P x :=
    (Finset.sum_erase_add P (into F P) hx).symm
  have sumrow : (∑ y ∈ P.erase x, into F P y) =
      mass F (P.erase x) + into F (P.erase x) x := by
    change _ = (∑ y ∈ P.erase x, into F (P.erase x) y) +
      (∑ y ∈ P.erase x, incidence F x y)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun y _ => (row y).trans (by rw [sym]))
  have xx : into F P x = into F (P.erase x) x := by
    simpa [incidence] using row x
  omega

noncomputable def payAt (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x : Fin n) :=
  4 * into (bare G) P x + 2 * into (markedGraph G) (liveSet G P) x

noncomputable def creditAt (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x : Fin n) :=
  into (markedGraph G) P x - into (markedGraph G) (liveSet G P) x

noncomputable def residual (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) :=
  2 * mass (bare G) P + mass (markedGraph G) P

inductive Walk (G : SimpleGraph (Fin n)) : ℕ → Finset (Fin n) → ℤ → ℤ → Prop where
  | root : Walk G 0 Finset.univ 0 0
  | step {j P p a x} : Walk G j P p a → Live G P x →
      Walk G (j + 1) (P.erase x) (p + payAt G P x) (a + creditAt G P x)

theorem pay_step {x : Fin n} (h : Live G P x) :
    0 ≤ payAt G P x ∧ 0 ≤ creditAt G P x ∧
      residual G P = residual G (P.erase x) + payAt G P x + 2 * creditAt G P x := by
  have b := into_nonneg (bare G) P x
  have m := into_nonneg (markedGraph G) (liveSet G P) x
  have c : into (markedGraph G) (liveSet G P) x ≤ into (markedGraph G) P x :=
    into_mono (markedGraph G) (Finset.filter_subset (Live G P) P) x
  have db := mass_erase (bare G) h.mem
  have dm := mass_erase (markedGraph G) h.mem
  unfold payAt creditAt residual
  omega

theorem accounting {j p a} (w : Walk G j P p a) :
    P.card + j = n ∧ 0 ≤ p ∧ 0 ≤ a ∧
      residual G P + p + 2 * a = residual G Finset.univ := by
  induction w with
  | root => simp
  | step _ h ih =>
    have := pay_step h
    have := Finset.card_erase_add_one h.mem
    omega

/-- A retained marked graph must leave both colours in each host triangle
on the remainder. -/
structure Trim (G : SimpleGraph (Fin n)) (P : Finset (Fin n))
    (D : SimpleGraph (Fin n)) (c : Fin n → Fin n → Bool) : Prop where
  sub : D ≤ markedGraph G
  symm : ∀ x y, c x y = c y x
  both : ∀ x y z, x ∈ P → y ∈ P → z ∈ P →
    G.Adj x y → G.Adj y z → G.Adj z x → ∀ b : Bool,
      (D.Adj x y ∧ c x y = b) ∨ (D.Adj y z ∧ c y z = b) ∨ (D.Adj z x ∧ c z x = b)

def side {D c} (t : Trim G P D c) (b : Bool) : SimpleGraph (Fin n) :=
  restrict {
    Adj := fun x y => graphBare G x y ∨ (D.Adj x y ∧ c x y = b)
    symm.symm := fun x y h => h.imp (graphBare_symm G)
      (fun e => ⟨e.1.symm, (t.symm y x).trans e.2⟩)
    loopless.irrefl := fun _ h => h.elim (fun e => G.irrefl e.1)
      (fun e => D.irrefl e.1) } P

theorem untrimmed {c} (h : GoodColouring (restrict (markedGraph G) P) c) :
    Trim G P (markedGraph G) c := by
  refine ⟨le_rfl, h.1, ?_⟩
  intro x y z hx hy hz xy yz zx b
  have a : (markedGraph G).Adj x y := ⟨xy, z, zx, yz.symm⟩
  have d : (markedGraph G).Adj y z := ⟨yz, x, xy, zx.symm⟩
  have e : (markedGraph G).Adj z x := ⟨zx, y, yz, xy.symm⟩
  have no := h.2 x y z ⟨a,hx,hy⟩ ⟨d,hy,hz⟩ ⟨e,hz,hx⟩
  cases b <;> cases hxy : c x y <;> cases hyz : c y z <;> cases hzx : c z x <;>
    simp_all

theorem side_triangleFree {D c} (t : Trim G P D c) (b : Bool) :
    (side t b).CliqueFree 3 := by
  intro T hT
  obtain ⟨x,y,z,xy,xz,yz,_⟩ := SimpleGraph.is3Clique_iff.mp hT
  have host {u v} (e : (side t b).Adj u v) : G.Adj u v :=
    e.1.elim (fun a => a.1) (fun a => (t.sub a.1).1)
  have miss {u v} (e : (side t b).Adj u v) (d : D.Adj u v ∧ c u v = !b) : False := by
    obtain a | a := e.1
    · exact a.2 (t.sub d.1).2
    · cases b <;> simp_all
  have h := t.both x y z xy.2.1 yz.2.1 xz.2.2 (host xy) (host yz) (host xz).symm (!b)
  exact h.elim (miss xy) (fun h => h.elim (miss yz) (miss xz.symm))

theorem side_cap {D c} (t : Trim G P D c) (b : Bool) (cap : graphCap G (safeCap n))
    (S : Finset (Fin n)) (inc : S ⊆ P) (ind : (side t b).IsIndepSet S) :
    S.card ≤ safeCap n := by
  apply (graphCap_iff_order67Cap G _).mp cap S
  constructor
  · intro x hx y hy z hz tri
    obtain ⟨xy,xz,yz⟩ := tri
    have no {u v} (hu : u ∈ S) (hv : v ∈ S) (e : D.Adj u v ∧ c u v = b) : False :=
      ind hu hv e.1.ne ⟨Or.inr e, inc hu, inc hv⟩
    exact (t.both x y z (inc hx) (inc hy) (inc hz) xy yz xz.symm b).elim
      (no hx hy) (fun h => h.elim (no hy hz) (no hz hx))
  · intro x hx y hy bareEdge
    exact ind hx hy bareEdge.1.ne ⟨Or.inl bareEdge, inc hx, inc hy⟩

def comparisons {D c} (t : Trim G P D c) (cap : graphCap G (safeCap n)) :
    TerminalComparisonGraphs n (· ∈ P) where
  graph₀ := side t false
  graph₁ := side t true
  triangleFree₀ := side_triangleFree t false
  triangleFree₁ := side_triangleFree t true
  supported₀ := fun {_ _} e => e.2
  supported₁ := fun {_ _} e => e.2
  independentBound₀ := fun S inc => side_cap t false cap S (fun _ h => inc _ h)
  independentBound₁ := fun S inc => side_cap t true cap S (fun _ h => inc _ h)

theorem terminal_comparisons (cap : graphCap G (safeCap n))
    (h : GraphColourable (restrict (markedGraph G) P)) :
    Nonempty (TerminalComparisonGraphs n (· ∈ P)) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨comparisons (untrimmed hc) cap⟩

theorem side_mass {D c} (t : Trim G P D c) :
    mass (side t false) P + mass (side t true) P =
      2 * mass (bare G) P + mass D P := by
  unfold mass into
  rw [two_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y hy
  by_cases hd : D.Adj x y
  · have hb : ¬ graphBare G x y := fun h => h.2 (t.sub hd).2
    cases hc : c x y <;> simp [incidence, side, restrict, bare, hx, hy, hd, hb, hc]
  · by_cases hb : graphBare G x y <;>
      simp [incidence, side, restrict, bare, hx, hy, hd, hb]

noncomputable def widthScore (G : SimpleGraph (Fin n)) (r : Fin n → ℕ) : ℤ :=
  ∑ x, Erdos151.Order67.LowerPrices.width (graphDegree G x) (graphDegree (bare G) x) (r x)

noncomputable def saving (G : SimpleGraph (Fin n)) (r : Fin n → ℕ) :=
  3 * residual G Finset.univ - widthScore G r

/-- The structural trimming obligation is the cost of the host's star and
leaf discounts, offset by the credit already earned on this walk. -/
theorem terminal_width_mass {D c j p a} (t : Trim G P D c) (w : Walk G j P p a)
    {r : Fin n → ℕ} (bill : saving G r ≤
      3 * (mass (markedGraph G) P - mass D P) + 6 * a) :
    3 * (mass (side t false) P + mass (side t true) P + p) ≤ widthScore G r := by
  have h := (accounting w).2.2.2
  rw [side_mass t]
  unfold saving at bill
  unfold residual at h bill
  omega

theorem into_card (F : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n) :
    into F A x = ((A.filter (F.Adj x)).card : ℤ) := by
  simp [into, incidence]

theorem live_degree (h4 : G.CliqueFree 4) {x : Fin n} (h : Live G P x) :
    8 ≤ ((liveSet G P).filter ((markedGraph G).Adj x)).card := by
  obtain ⟨Q, w, sub, hx⟩ := h
  obtain ⟨y, hy⟩ := hx
  have le : graphDegree Q x ≤ ((liveSet G P).filter ((markedGraph G).Adj x)).card := by
    apply Finset.card_le_card
    intro z hz
    have edge := (Finset.mem_filter.mp hz).2
    have support : z ∈ Q.support := ⟨x, edge.symm⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨sub z support, Q, w, sub, support⟩, w.1 edge⟩
  exact (witnessDegree h4 w hy).trans le

theorem payAt_ge_sixteen (h4 : G.CliqueFree 4) {x : Fin n} (h : Live G P x) :
    16 ≤ payAt G P x := by
  have hd := live_degree h4 h
  have hb := into_nonneg (bare G) P x
  unfold payAt
  rw [into_card (markedGraph G)]
  omega

theorem mass_univ (F : SimpleGraph (Fin n)) : mass F Finset.univ = twice F := by
  simp only [mass, into_card, twice, graphDegree]

theorem twice_eq_edges (F : SimpleGraph (Fin n)) : twice F = 2 * graphEdgeCount F := by
  have eq (x : Fin n) : graphDegree F x = F.degree x := by
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
    rfl
  unfold twice graphEdgeCount
  simp_rw [eq, ← Nat.cast_sum, F.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]

theorem supported_mass {F : SimpleGraph (Fin n)}
    (h : ∀ ⦃x y⦄, F.Adj x y → x ∈ P ∧ y ∈ P) :
    mass F P = 2 * graphEdgeCount F := by
  rw [← twice_eq_edges, ← mass_univ]
  have row (x : Fin n) : into F P x = into F Finset.univ x := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro y _ hy
    simp [incidence, show ¬ F.Adj x y from fun e => hy (h e).2]
  unfold mass
  simp_rw [row]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  apply Finset.sum_eq_zero
  intro y _
  simp [incidence, show ¬ F.Adj x y from fun e => hx (h e).1]

theorem conservation {j p a} (w : Walk G j P p a) :
    residual G P + p + 2 * a = 2 * twice (bare G) + twice (markedGraph G) := by
  simpa only [residual, mass_univ] using (accounting w).2.2.2

/-- Excess in the host-marked graph induced by the surviving witness union. -/
noncomputable def energy (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) :=
  exc (restrict (markedGraph G) (liveSet G P))

theorem terminal_width {D c j p a} (t : Trim G P D c) (w : Walk G j P p a)
    {r : Fin n → ℕ} (bill : saving G r ≤
      3 * (mass (markedGraph G) P - mass D P) + 6 * a) :
    TerminalWidth (widthScore G r) (graphEdgeCount (side t false))
      (graphEdgeCount (side t true)) p := by
  have h := terminal_width_mass t w bill
  rw [supported_mass (F := side t false) (fun {_ _} e => e.2),
    supported_mass (F := side t true) (fun {_ _} e => e.2)] at h
  unfold TerminalWidth
  omega

/-- When the walk credit covers the saving, both comparisons can retain every
marked edge in the remainder. -/
theorem terminal_width_of_credit {c j p a}
    (good : GoodColouring (restrict (markedGraph G) P) c) (w : Walk G j P p a)
    {r : Fin n → ℕ} (credit : saving G r ≤ 6 * a) :
    TerminalWidth (widthScore G r) (graphEdgeCount (side (untrimmed good) false))
      (graphEdgeCount (side (untrimmed good) true)) p := by
  apply terminal_width (untrimmed good) w
  simpa using credit

theorem exists_live_of_bad (bad : ¬ GraphColourable (restrict (markedGraph G) P)) :
    ∃ x, Live G P x := by
  have noColour : ¬ Erdos151.Order67.Reduction.Colourable
      (toOrderGraph (restrict (markedGraph G) P)) :=
    fun h => bad (graphColourable_iff_orderColourable.mpr h)
  obtain ⟨Q, sub, minimal⟩ := Erdos151.Order67.Reduction.exists_minimal noColour
  let F := ofOrderGraph Q
  have eq : toOrderGraph F = Q := toOrderGraph_ofOrderGraph Q
  have wit : Witness G F := by
    refine ⟨fun {x y} e => ?_, minimal_iff_orderMinimal.mpr (eq.symm ▸ minimal)⟩
    have e' : Q.adj x y := eq ▸ (show (toOrderGraph F).adj x y from e)
    exact (sub e').1
  obtain ⟨x, y, edge⟩ := Erdos151.Order67.WitnessCore.support_nonempty minimal
  have live : Live G P x := by
    refine ⟨F, wit, ?_, y, edge⟩
    rintro v ⟨u, e⟩
    exact (sub (show Q.adj v u from e)).2.1
  exact ⟨x, live⟩

theorem stop_exists {P : Finset (Fin n)} {j p a} (w : Walk G j P p a) :
    ∃ i S b d, Walk G i S b d ∧ GraphColourable (restrict (markedGraph G) S) := by
  by_cases good : GraphColourable (restrict (markedGraph G) P)
  · exact ⟨j, P, p, a, w, good⟩
  · obtain ⟨x, live⟩ := exists_live_of_bad good
    exact stop_exists (w.step live)
termination_by P.card
decreasing_by exact Finset.card_erase_lt_of_mem live.mem

theorem payment_floor (h4 : G.CliqueFree 4) {j p a} (w : Walk G j P p a) :
    16 * (j : ℤ) ≤ p := by
  induction w with
  | root => simp
  | step _ h ih =>
    have := payAt_ge_sixteen h4 h
    omega

/-- Accounting provides the width bound for the same trimming used in the
endpoint price and required-payment inequalities. -/
theorem endpoint_exclusion {D c j p a} (t : Trim G P D c) (w : Walk G j P p a)
    {r : Fin n → ℕ} {U : ℤ}
    (bill : saving G r ≤ 3 * (mass (markedGraph G) P - mass D P) + 6 * a)
    (price : EndpointPrice (widthScore G r) U)
    (paid : RequiredPayment U (graphEdgeCount (side t false))
      (graphEdgeCount (side t true)) p) : False :=
  same_walk_contradiction (terminal_width t w bill) price paid

end PaidDeletion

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

namespace PaidDeletion

theorem energy_mono {n : ℕ} {G : SimpleGraph (Fin n)} (h4 : G.CliqueFree 4)
    {A B : Finset (Fin n)} (sub : A ⊆ B) : energy G A ≤ energy G B := by
  let F := restrict (markedGraph G) (liveSet G A)
  let H := restrict (markedGraph G) (liveSet G B)
  have liveSub : liveSet G A ⊆ liveSet G B := by
    intro x hx
    obtain ⟨hxA, Q, w, inside, hxQ⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨sub hxA, Q, w, fun v hv => sub (inside v hv), hxQ⟩
  have edges {x y} (h : F.Adj x y) : H.Adj x y :=
    ⟨h.1, liveSub h.2.1, liveSub h.2.2⟩
  change exc F ≤ exc H
  rw [exc_eq_sum F, exc_eq_sum H]
  apply Finset.sum_le_sum
  intro x _
  by_cases f : ∃ y, F.Adj x y
  · have h : ∃ y, H.Adj x y := let ⟨y, e⟩ := f; ⟨y, edges e⟩
    have deg : graphDegree F x ≤ graphDegree H x := by
      apply Finset.card_le_card
      intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, edges (Finset.mem_filter.mp hy).2⟩
    simp [f, h, deg]
  have zero : graphDegree F x = 0 := by
    unfold graphDegree
    rw [Finset.filter_eq_empty_iff.mpr (fun y _ e => f ⟨y,e⟩)]
    rfl
  by_cases h : ∃ y, H.Adj x y
  · obtain ⟨y, edge⟩ := h
    have hx : x ∈ liveSet G B := edge.2.1
    have deg : graphDegree H x = ((liveSet G B).filter ((markedGraph G).Adj x)).card := by
      unfold graphDegree
      congr 1
      ext v
      simp [H, restrict, hx, and_comm]
    have low := live_degree h4 (Finset.mem_filter.mp hx).2
    simp only [f, show (∃ v, H.Adj x v) from ⟨y, edge⟩, if_false, if_true, zero, Nat.cast_zero]
    omega
  · simp [f, h, zero]

end PaidDeletion

namespace PaidDeletion

variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}

theorem liveSet_subset (h : A ⊆ B) : liveSet G A ⊆ liveSet G B := by
  intro x hx
  obtain ⟨ha, Q, w, sub, hit⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨h ha, Q, w, fun v hv => h (sub v hv), hit⟩

theorem support_live (x : Fin n) :
    x ∈ (restrict (markedGraph G) (liveSet G A)).support ↔ x ∈ liveSet G A := by
  constructor
  · rintro ⟨y, e⟩
    exact e.2.1
  · intro hx
    obtain ⟨Q, w, sub, y, e⟩ := (Finset.mem_filter.mp hx).2
    exact ⟨y, w.1 e, hx, Finset.mem_filter.mpr ⟨sub y ⟨x,e.symm⟩, Q,w,sub,x,e.symm⟩⟩

theorem restrict_degree {F : SimpleGraph (Fin n)} {x : Fin n} (hx : x ∈ A) :
    graphDegree (restrict F A) x = (A.filter (F.Adj x)).card := by
  unfold graphDegree
  congr 1
  ext y
  simp [restrict, hx, and_comm]

theorem mass_restrict (F : SimpleGraph (Fin n)) :
    mass (restrict F A) Finset.univ = mass F A := by
  unfold mass
  have eq : Finset.univ.filter (· ∈ A) = A := by ext x; simp
  have sumEq : (∑ x ∈ A, into F A x) =
      ∑ x : Fin n, if x ∈ A then into F A x else 0 := by
    rw [← Finset.sum_filter, eq]
  rw [sumEq]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ A
  · rw [if_pos hx, into_card, into_card]
    exact_mod_cast restrict_degree (F := F) hx
  · simp [hx, into_card, restrict]

theorem support_card_live :
    order (restrict (markedGraph G) (liveSet G A)) = (liveSet G A).card := by
  unfold order gcount graphSupport
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (SimpleGraph.mem_support (G := restrict (markedGraph G) (liveSet G A))).symm.trans
    (support_live x)

theorem energy_sum :
    energy G A = ∑ x ∈ liveSet G A, (into (markedGraph G) (liveSet G A) x - 8) := by
  unfold energy exc
  rw [support_card_live, ← mass_univ, mass_restrict, mass, Finset.sum_sub_distrib]
  simp [mul_comm]

/-- Oriented from the first side, so disjoint sides count each cut edge once. -/
noncomputable def cutMass (F : SimpleGraph (Fin n)) (S T : Finset (Fin n)) : ℤ :=
  ∑ x ∈ S, into F T x

noncomputable def lostWeight (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) : ℤ :=
  ∑ x ∈ liveSet G B \ liveSet G A, (into (markedGraph G) (liveSet G B) x - 8)

theorem energy_drop (sub : A ⊆ B) :
    energy G B - energy G A = lostWeight G A B +
      cutMass (markedGraph G) (liveSet G A) (liveSet G B \ liveSet G A) := by
  have hl := liveSet_subset (G := G) sub
  have row (x : Fin n) : into (markedGraph G) (liveSet G B) x =
      into (markedGraph G) (liveSet G A) x +
        into (markedGraph G) (liveSet G B \ liveSet G A) x := by
    unfold into
    rw [add_comm, Finset.sum_sdiff hl]
  rw [energy_sum (A := A), energy_sum (A := B)]
  unfold lostWeight cutMass
  have total := Finset.sum_sdiff (f := fun x => into (markedGraph G) (liveSet G B) x - 8) hl
  have same : (∑ x ∈ liveSet G A, (into (markedGraph G) (liveSet G B) x - 8)) =
      ∑ x ∈ liveSet G A, (into (markedGraph G) (liveSet G A) x - 8 +
        into (markedGraph G) (liveSet G B \ liveSet G A) x) :=
    Finset.sum_congr rfl fun x _ => by rw [row]; omega
  rw [same] at total
  rw [Finset.sum_add_distrib] at total
  omega

theorem energy_drop_degrees (sub : A ⊆ B) :
    energy G B - energy G A =
      (∑ v ∈ liveSet G B \ liveSet G A,
        ((graphDegree (restrict (markedGraph G) (liveSet G B)) v : ℤ) - 8)) +
      cutMass (markedGraph G) (liveSet G A) (liveSet G B \ liveSet G A) := by
  rw [energy_drop sub]
  congr 1
  unfold lostWeight
  apply Finset.sum_congr rfl
  intro v hv
  rw [into_card, restrict_degree (Finset.mem_sdiff.mp hv).1]

theorem live_weight_nonneg (h4 : G.CliqueFree 4) {x : Fin n} (hx : x ∈ liveSet G B) :
    0 ≤ into (markedGraph G) (liveSet G B) x - 8 := by
  have d := live_degree h4 (Finset.mem_filter.mp hx).2
  rw [into_card]
  omega

theorem energy_nonneg (h4 : G.CliqueFree 4) : 0 ≤ energy G B := by
  rw [energy_sum]
  exact Finset.sum_nonneg fun _ hx => live_weight_nonneg h4 hx

theorem lost_nonneg (h4 : G.CliqueFree 4) : 0 ≤ lostWeight G A B :=
  Finset.sum_nonneg fun _ hx => live_weight_nonneg h4 (Finset.mem_sdiff.mp hx).1

theorem lost_witness (h4 : G.CliqueFree 4) {Q : SimpleGraph (Fin n)}
    (w : Witness G Q) (off : ∀ x ∈ Q.support, x ∈ liveSet G B \ liveSet G A) :
    exc Q ≤ lostWeight G A B := by
  rw [exc_eq_sum]
  unfold lostWeight
  let T := liveSet G B \ liveSet G A
  let f (x : Fin n) := (graphDegree Q x : ℤ) - 8 * (if ∃ y, Q.Adj x y then 1 else 0)
  have zero {x} (hx : x ∉ Q.support) : graphDegree Q x = 0 := by
    unfold graphDegree
    have empty : Finset.univ.filter (Q.Adj x) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun y _ e => hx ⟨y,e⟩
    rw [empty]
    rfl
  change (∑ x, f x) ≤ _
  have eq : (∑ x ∈ T, f x) = ∑ x, f x := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    have no : x ∉ Q.support := fun h => hx (off x h)
    simp [f, zero no, show ¬ ∃ y, Q.Adj x y from no]
  rw [← eq]
  apply Finset.sum_le_sum
  intro x hx
  by_cases h : x ∈ Q.support
  · have deg : graphDegree Q x ≤ ((liveSet G B).filter ((markedGraph G).Adj x)).card := by
      apply Finset.card_le_card
      intro y hy
      have e := (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (off y ⟨x,e.symm⟩)).1, w.1 e⟩
    rw [into_card]
    simp only [f, if_pos (show ∃ y, Q.Adj x y from h)]
    omega
  · have low := live_weight_nonneg h4 (Finset.mem_sdiff.mp hx).1
    simpa [f, zero h, show ¬ ∃ y, Q.Adj x y from h] using low

theorem lost_witness_except (h4 : G.CliqueFree 4) {Q : SimpleGraph (Fin n)}
    {x : Fin n} (w : Witness G Q) (hit : x ∈ Q.support)
    (off : ∀ v ∈ Q.support, v ∈ liveSet G B \ liveSet G A) :
    exc Q - ((graphDegree Q x : ℤ) - 8) ≤
      ∑ v ∈ (liveSet G B \ liveSet G A).erase x,
        (into (markedGraph G) (liveSet G B) v - 8) := by
  rw [exc_eq_sum]
  let T := liveSet G B \ liveSet G A
  let f (v : Fin n) := (graphDegree Q v : ℤ) - 8 * (if ∃ y, Q.Adj v y then 1 else 0)
  have hx : x ∈ T := off x hit
  have fx : f x = (graphDegree Q x : ℤ) - 8 := by
    simp [f, show ∃ y, Q.Adj x y from hit]
  change (∑ v, f v) - _ ≤ _
  have eq : (∑ v ∈ T, f v) = ∑ v, f v := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hv
    have no : ¬ ∃ y, Q.Adj v y := fun e => hv (off v e)
    have empty : Finset.univ.filter (Q.Adj v) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun y _ e => no ⟨y,e⟩
    simp [f, graphDegree, empty, no]
  rw [← eq, ← Finset.sum_erase_add T f hx, fx, add_sub_cancel_right]
  apply Finset.sum_le_sum
  intro v hv
  by_cases h : v ∈ Q.support
  · have deg : graphDegree Q v ≤ ((liveSet G B).filter ((markedGraph G).Adj v)).card := by
      apply Finset.card_le_card
      intro y hy
      have e := (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (off y ⟨v,e.symm⟩)).1, w.1 e⟩
    rw [into_card]
    simp only [f, if_pos (show ∃ y, Q.Adj v y from h)]
    omega
  · have no : ¬ ∃ y, Q.Adj v y := h
    have empty : Finset.univ.filter (Q.Adj v) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun y _ e => no ⟨y,e⟩
    have low := live_weight_nonneg h4 (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hv)).1
    simpa [f, graphDegree, empty, no] using low

end PaidDeletion

namespace PaidDeletion

variable {n : ℕ} {G : SimpleGraph (Fin n)} {P : Finset (Fin n)}

theorem energy_contains (h4 : G.CliqueFree 4) {Q : SimpleGraph (Fin n)}
    (w : Witness G Q) (inside : ∀ v ∈ Q.support, v ∈ P) : exc Q ≤ energy G P := by
  have h := lost_witness h4 w (A := ∅) (B := P) (fun v hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨inside v hv, Q,w,inside,hv⟩, by simp [liveSet]⟩)
  have empty : liveSet G ∅ = ∅ := Finset.filter_empty _
  simpa only [lostWeight, empty, Finset.sdiff_empty, ← energy_sum] using h

theorem cutMass_card (F : SimpleGraph (Fin n)) (S T : Finset (Fin n)) :
    cutMass F S T = (((S ×ˢ T).filter fun e => F.Adj e.1 e.2).card : ℤ) := by
  unfold cutMass into incidence
  rw [← Finset.sum_product (f := fun e : Fin n × Fin n => if F.Adj e.1 e.2 then (1 : ℤ) else 0)]
  exact Finset.sum_boole _ _

theorem witness_cut_lower (h4 : G.CliqueFree 4) {Q : SimpleGraph (Fin n)}
    (w : Witness G Q) {S U : Finset (Fin n)}
    (inU : ∀ v ∈ Q.support, v ∈ U)
    (left : ∃ v, v ∈ Q.support ∧ v ∈ S)
    (right : ∃ v, v ∈ Q.support ∧ v ∉ S) :
    8 ≤ cutMass (markedGraph G) S (U \ S) := by
  have cut := CriticalCut.cut_eight (orderK4Free_of_witness h4 w)
    (minimal_iff_orderMinimal.mp w.2) (· ∈ S) left right
  have comparison : CriticalCut.crossEdges (toOrderGraph Q) (· ∈ S) ⊆
      (S ×ˢ (U \ S)).filter (fun e => (markedGraph G).Adj e.1 e.2) := by
    intro e he
    obtain ⟨sl, sr, edge⟩ := CriticalCut.cross_mem.mp (Finset.mem_toList.mpr he)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨sl, Finset.mem_sdiff.mpr ⟨inU _ ⟨_,edge.symm⟩, sr⟩⟩, w.1 edge⟩
  have hc := Finset.card_le_card comparison
  rw [cutMass_card]
  omega

/-- A split witness pays for the cut and for the deleted vertex's own
internal excess as separate terms. -/
theorem energy_erase_with_extra (h4 : G.CliqueFree 4)
    {x : Fin n} {Q : SimpleGraph (Fin n)} (w : Witness G Q)
    (inside : ∀ v ∈ Q.support, v ∈ P) (hit : x ∈ Q.support)
    (meets : ∃ v, v ∈ Q.support ∧ v ∈ liveSet G (P.erase x)) :
    energy G (P.erase x) + 8 + (into (markedGraph G) (liveSet G P) x - 8) ≤ energy G P := by
  have out : x ∉ liveSet G (P.erase x) :=
    fun h => Finset.notMem_erase x P (Finset.mem_filter.mp h).1
  have inU (v) (hv : v ∈ Q.support) : v ∈ liveSet G P :=
    Finset.mem_filter.mpr ⟨inside v hv, Q, w, inside, hv⟩
  have cut := witness_cut_lower h4 w inU meets ⟨x, hit, out⟩
  have drop := energy_drop (G := G) (Finset.erase_subset x P)
  have lost : into (markedGraph G) (liveSet G P) x - 8 ≤ lostWeight G (P.erase x) P :=
    Finset.single_le_sum (f := fun v => into (markedGraph G) (liveSet G P) v - 8)
      (fun v hv => live_weight_nonneg h4 (Finset.mem_sdiff.mp hv).1)
      (Finset.mem_sdiff.mpr ⟨inU x hit, out⟩)
  omega

theorem energy_erase_of_degree_price (h4 : G.CliqueFree 4)
    {x : Fin n} {Q : SimpleGraph (Fin n)} (w : Witness G Q)
    (inside : ∀ v ∈ Q.support, v ∈ P) (hit : x ∈ Q.support)
    (price : (graphDegree Q x : ℤ) ≤ exc Q) :
    energy G (P.erase x) + 8 + (into (markedGraph G) (liveSet G P) x - 8) ≤ energy G P := by
  let S := liveSet G (P.erase x)
  let U := liveSet G P
  by_cases meets : ∃ v, v ∈ Q.support ∧ v ∈ S
  · exact energy_erase_with_extra h4 w inside hit meets
  have inU (v) (hv : v ∈ Q.support) : v ∈ U :=
    Finset.mem_filter.mpr ⟨inside v hv, Q,w,inside,hv⟩
  have off (v) (hv : v ∈ Q.support) : v ∈ U \ S :=
    Finset.mem_sdiff.mpr ⟨inU v hv, fun h => meets ⟨v,hv,h⟩⟩
  have lost := lost_witness_except h4 w hit off
  have drop := energy_drop (G := G) (Finset.erase_subset x P)
  have split := Finset.sum_erase_add (U \ S)
    (fun v => into (markedGraph G) U v - 8) (off x hit)
  have cross : 0 ≤ cutMass (markedGraph G) S (U \ S) :=
    Finset.sum_nonneg fun v _ => into_nonneg _ _ v
  change _ - _ = (∑ v ∈ U \ S, (into (markedGraph G) U v - 8)) +
    cutMass (markedGraph G) S (U \ S) at drop
  change _ ≤ ∑ v ∈ (U \ S).erase x, (into (markedGraph G) U v - 8) at lost
  change energy G (P.erase x) + 8 + (into (markedGraph G) U x - 8) ≤ energy G P
  omega

theorem energy_erase_of_cap_floor (h4 : G.CliqueFree 4) {C : ℕ} (cap : graphCap G C)
    (floor : ∀ Q, Witness G Q → (C : ℤ) ≤ exc Q)
    {x : Fin n} (hx : Live G P x) :
    energy G (P.erase x) + 8 + (into (markedGraph G) (liveSet G P) x - 8) ≤ energy G P := by
  obtain ⟨Q,w,sub,hit⟩ := hx
  apply energy_erase_of_degree_price h4 w sub hit
  have d : graphDegree Q x ≤ graphDegree G x := by
    apply Finset.card_le_card
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, (w.1 (Finset.mem_filter.mp hy).2).1⟩
  have h := graphDegree_le_of_cap h4 cap x
  have f := floor Q w
  omega

/-- Every minimal witness must have excess at least eight. The lost-witness
case uses this floor, including when there are no surviving live vertices. -/
def WitnessExcessFloor (G : SimpleGraph (Fin n)) : Prop :=
  ∀ Q, Witness G Q → 8 ≤ exc Q

theorem energy_erase (h4 : G.CliqueFree 4) (floor : WitnessExcessFloor G)
    {x : Fin n} (hx : Live G P x) :
    energy G (P.erase x) + 8 ≤ energy G P := by
  let S := liveSet G (P.erase x)
  let U := liveSet G P
  have decomp := energy_drop (G := G) (Finset.erase_subset x P)
  have nonneg := lost_nonneg (A := P.erase x) (B := P) h4
  obtain ⟨Q,w,inside,hit⟩ := hx
  have out : x ∉ S := fun h => Finset.notMem_erase x P (Finset.mem_filter.mp h).1
  have inU (v) (hv : v ∈ Q.support) : v ∈ U :=
    Finset.mem_filter.mpr ⟨inside v hv, Q, w, inside, hv⟩
  by_cases meets : ∃ v, v ∈ Q.support ∧ v ∈ S
  · have hc := witness_cut_lower h4 w inU meets ⟨x, hit, out⟩
    change _ - _ = _ + cutMass (markedGraph G) S (U \ S) at decomp
    omega
  · have lost := lost_witness h4 w (A := P.erase x) (B := P) fun v hv =>
      Finset.mem_sdiff.mpr ⟨inU v hv, fun hs => meets ⟨v,hv,hs⟩⟩
    have hq := floor Q w
    have hc : 0 ≤ cutMass (markedGraph G) S (U \ S) :=
      Finset.sum_nonneg fun v _ => into_nonneg _ _ v
    change _ - _ = _ + cutMass (markedGraph G) S (U \ S) at decomp
    omega

theorem witnessExcessFloor_of_facts {F : FactsParams n}
    (facts : Facts G F) (eight : 8 ≤ F.excessBound) : WitnessExcessFloor G := by
  intro Q w
  have := facts.individual Q w
  omega

theorem liveSet_univ (v : Fin n) : v ∈ liveSet G Finset.univ ↔ active G v := by
  simp only [liveSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨Q,w,_,hv⟩ => ⟨Q,w,hv⟩, fun ⟨Q,w,hv⟩ => ⟨Q,w,fun _ _ => Finset.mem_univ _,hv⟩⟩

theorem energy_root (G : SimpleGraph (Fin n)) :
    energy G Finset.univ = exc (J G) := by
  have e : restrict (markedGraph G) (liveSet G Finset.univ) = J G := by
    ext x y
    change (_ ∧ x ∈ liveSet G Finset.univ ∧ y ∈ liveSet G Finset.univ) ↔
      (_ ∧ active G x ∧ active G y)
    rw [liveSet_univ, liveSet_univ]
  unfold energy
  rw [e]

theorem energy_accounting (h4 : G.CliqueFree 4) (floor : WitnessExcessFloor G)
    {j p a} (w : Walk G j P p a) :
    energy G P + 8 * (j : ℤ) ≤ exc (J G) ∧
      16 * (j : ℤ) ≤ p ∧ P.card + j = n ∧ 0 ≤ a ∧
      residual G P + p + 2 * a = 2 * twice (bare G) + twice (markedGraph G) := by
  refine ⟨?_, payment_floor h4 w, (accounting w).1, (accounting w).2.2.1, conservation w⟩
  induction w with
  | root => simp [energy_root]
  | step _ h ih =>
    have := energy_erase h4 floor h
    omega

theorem depth_bound (h4 : G.CliqueFree 4) (floor : WitnessExcessFloor G)
    {j p a} (w : Walk G j P p a) : 8 * (j : ℤ) ≤ exc (J G) := by
  have := (energy_accounting h4 floor w).1
  have := energy_nonneg (G := G) (B := P) h4
  omega

theorem terminal_live_empty (good : GraphColourable (restrict (markedGraph G) P)) :
    liveSet G P = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨Q,w,sub,_⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨c,hc⟩ := good
  have edge {i j} (e : Q.Adj i j) : (restrict (markedGraph G) P).Adj i j :=
    ⟨w.1 e, sub i ⟨j,e⟩, sub j ⟨i,e.symm⟩⟩
  exact w.2.1 ⟨c,hc.1,fun _ _ _ a b d => hc.2 _ _ _ (edge a) (edge b) (edge d)⟩

theorem terminal_energy_zero
    (good : GraphColourable (restrict (markedGraph G) P)) : energy G P = 0 := by
  simp [energy_sum, terminal_live_empty good]

end PaidDeletion

namespace PaidDeletion

open GeneralAllowance

variable {n : ℕ} {F : SimpleGraph (Fin n)} {P : Finset (Fin n)}

theorem restrict_edge_mass (F : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    mass F S = 2 * graphEdgeCount (restrict F S) := by
  rw [← mass_restrict F, mass_univ, twice_eq_edges]

private theorem restrict_floor_bound {C m f : ℕ}
    (floor : ComparisonEdgeFloor (N := n) C m f)
    (size : P.card = m) (tf : F.CliqueFree 3)
    (cap : ∀ T : Finset (Fin n), T ⊆ P → F.IsIndepSet (T : Set (Fin n)) → T.card ≤ C) :
    (f : ℤ) ≤ graphEdgeCount (restrict F P) := by
  have htf : (restrict F P).CliqueFree 3 := by
    intro S h
    apply tf S
    refine ⟨?_,h.2⟩
    intro x hx y hy ne
    exact (h.1 hx hy ne).1
  have h := floor P (restrict F P) size htf (fun {_ _} e => e.2) (by
    intro T sub ind
    apply cap T sub
    intro x hx y hy ne edge
    exact ind hx hy ne ⟨edge, sub hx, sub hy⟩)
  unfold graphEdgeCount
  exact_mod_cast h

private theorem into_partition (F : SimpleGraph (Fin n)) {S T : Finset (Fin n)}
    (sub : T ⊆ S) (x : Fin n) : into F S x = into F T x + into F (S \ T) x := by
  unfold into
  rw [add_comm, Finset.sum_sdiff sub]

theorem mass_partition (F : SimpleGraph (Fin n)) {S T : Finset (Fin n)} (sub : T ⊆ S) :
    mass F S = mass F T + mass F (S \ T) + 2 * cutMass F T (S \ T) := by
  have sym : cutMass F (S \ T) T = cutMass F T (S \ T) := by
    unfold cutMass into
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      simp only [incidence, F.adj_comm y x]
  have total := Finset.sum_sdiff (f := into F S) sub
  have rows (R : Finset (Fin n)) : (∑ x ∈ R, into F S x) =
      (∑ x ∈ R, into F T x) + ∑ x ∈ R, into F (S \ T) x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => into_partition F sub x
  rw [rows, rows] at total
  change cutMass F (S \ T) T + mass F (S \ T) +
    (mass F T + cutMass F T (S \ T)) = mass F S at total
  omega

private theorem into_eq_degree (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
  (supported : ∀ ⦃x y⦄, G.Adj x y → x ∈ S ∧ y ∈ S) (y : Fin n) :
    into G S y = (graphDegree G y : ℤ) := by
  rw [into_card]
  unfold graphDegree
  congr 2
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.right, fun h => ⟨(supported h).2,h⟩⟩

/-- The closed-neighbourhood charge at any vertex, before averaging. -/
theorem comparison_closed_charge {C m : ℕ} {b : ℕ → ℕ}
    {S : Finset (Fin n)} {G : SimpleGraph (Fin n)} {x : Fin n}
    (size : S.card = m) (tf : G.CliqueFree 3)
    (supported : ∀ ⦃x y⦄, G.Adj x y → x ∈ S ∧ y ∈ S)
    (cap : ∀ T : Finset (Fin n), T ⊆ S → G.IsIndepSet (T : Set (Fin n)) → T.card ≤ C)
    (hx : x ∈ S)
    (closed : ∀ d, d ≤ C → d < m →
      ComparisonEdgeFloor (N := n) (C-1) (m-d-1) (b d)) :
    graphDegree G x ≤ C ∧ graphDegree G x < m ∧
      (∑ y ∈ S.filter (G.Adj x), (graphDegree G y : ℤ)) + (b (graphDegree G x) : ℤ) ≤
        graphEdgeCount G := by
  let d := graphDegree G x
  let A := S.filter (G.Adj x)
  let T := S \ A
  let B := T.erase x
  have Asub : A ⊆ S := Finset.filter_subset _ _
  have inneigh (y : Fin n) : y ∈ A ↔ G.Adj x y := by
    exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h =>
      Finset.mem_filter.mpr ⟨(supported h).2,h⟩⟩
  have dcard : A.card = d := by
    unfold d graphDegree
    congr 1
    ext y
    rw [inneigh]
    simp
  have Aind : G.IsIndepSet (A : Set (Fin n)) := by
    intro y hy z hz _ yz
    exact tf {x,y,z} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(inneigh y).mp hy,(inneigh z).mp hz,yz⟩)
  have dcap : d ≤ C := dcard ▸ cap A Asub Aind
  have xoff : x ∉ A := fun h => G.irrefl ((inneigh x).mp h)
  have dlt : d < m := by
    have h := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Asub,fun eq =>
      xoff (eq.symm ▸ hx)⟩)
    omega
  have xt : x ∈ T := Finset.mem_sdiff.mpr ⟨hx,xoff⟩
  have Bsub : B ⊆ S := fun _ h => Finset.sdiff_subset (Finset.mem_of_mem_erase h)
  have Bcard : B.card = m-d-1 := by
    have ht := Finset.card_sdiff_of_subset Asub
    have hb := Finset.card_erase_add_one xt
    change T.card = S.card - A.card at ht
    change B.card + 1 = T.card at hb
    omega
  have noCross (y : Fin n) (hy : y ∈ T) : ¬ G.Adj x y :=
    fun e => (Finset.mem_sdiff.mp hy).2 ((inneigh y).mpr e)
  have zero : into G T x = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    simp [incidence, noCross y hy]
  have bt := mass_erase G xt
  change mass G T = mass G B + 2 * into G T x at bt
  rw [zero, mul_zero, add_zero, restrict_edge_mass G B] at bt
  have Bcap (R : Finset (Fin n)) (sub : R ⊆ B)
      (ind : G.IsIndepSet (R : Set (Fin n))) : R.card ≤ C-1 := by
    have off : x ∉ R := fun h => Finset.notMem_erase x T (sub h)
    have ins : insert x R ⊆ S := by
      intro y hy
      exact (Finset.mem_insert.mp hy).elim (fun h => h.symm ▸ hx) (fun h => Bsub (sub h))
    have ii : G.IsIndepSet (↑(insert x R) : Set (Fin n)) := by
      intro y hy z hz ne edge
      have hy' : y = x ∨ y ∈ R := Finset.mem_insert.mp hy
      have hz' : z = x ∨ z ∈ R := Finset.mem_insert.mp hz
      by_cases ey : y = x
      · have hzR := hz'.resolve_left (fun ez => ne (ey.trans ez.symm))
        exact noCross z (Finset.mem_of_mem_erase (sub hzR)) (ey ▸ edge)
      by_cases ez : z = x
      · exact noCross y (Finset.mem_of_mem_erase (sub (hy'.resolve_left ey))) (ez ▸ edge.symm)
      exact ind (hy'.resolve_left ey) (hz'.resolve_left ez) ne edge
    have h := cap _ ins ii
    rw [Finset.card_insert_of_notMem off] at h
    omega
  have smallB := restrict_floor_bound (closed d dcap dlt) Bcard tf Bcap
  have noA (y : Fin n) (hy : y ∈ A) : into G A y = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    have none : ¬ G.Adj y z := fun h => Aind hy hz h.ne h
    simp [incidence, none]
  have cross : (∑ y ∈ A, (graphDegree G y : ℤ)) = cutMass G A T := by
    apply Finset.sum_congr rfl
    intro y hy
    have row := into_partition G Asub y
    change _ = _ + into G T y at row
    rw [into_eq_degree G S supported, noA y hy, zero_add] at row
    exact row
  have nonnegA : 0 ≤ mass G A :=
    Finset.sum_nonneg fun y _ => into_nonneg G A y
  have partition := mass_partition G Asub
  change mass G S = mass G A + mass G T + 2 * cutMass G A T at partition
  rw [supported_mass supported] at partition
  refine ⟨dcap,dlt,?_⟩
  change (∑ y ∈ A, (graphDegree G y : ℤ)) + (b d : ℤ) ≤ graphEdgeCount G
  omega

/-- A nonempty triangle-free remainder has a minimum degree d. The
three bounds use respectively the degree sum, deleting the vertex, and
deleting its closed neighbourhood. -/
theorem comparisonEdgeFloor_step {C m f a : ℕ} {b : ℕ → ℕ} (hm : 0 < m)
    (erase : ComparisonEdgeFloor (N := n) C (m-1) a)
    (closed : ∀ d, d ≤ C → d < m →
      ComparisonEdgeFloor (N := n) (C-1) (m-d-1) (b d))
    (combine : ∀ d, d ≤ C → d < m →
      f ≤ max ((m*d+1)/2) (max (d+a) (d*d+b d))) :
    ComparisonEdgeFloor (N := n) C m f := by
  intro S G size tf supported cap
  have nonempty : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x,hx,least⟩ := Finset.exists_min_image S (graphDegree G) nonempty
  let d := graphDegree G x
  obtain ⟨dcap,dlt,charge⟩ := comparison_closed_charge size tf supported cap hx closed
  have into_degree := into_eq_degree G S supported
  have cardA : (S.filter (G.Adj x)).card = d := by
    have h := into_degree x
    rw [into_card] at h
    exact_mod_cast h
  have first : (m : ℤ) * d ≤ mass G S := by
    have h : (∑ _ ∈ S, (d : ℤ)) ≤ ∑ y ∈ S, into G S y :=
      Finset.sum_le_sum fun y hy => by rw [into_degree]; exact_mod_cast least y hy
    simpa [mass, size, nsmul_eq_mul] using h
  have small : (a : ℤ) ≤ graphEdgeCount (restrict G (S.erase x)) :=
    restrict_floor_bound erase (by rw [Finset.card_erase_of_mem hx, size]) tf
      (fun R sub ind => cap R (sub.trans (Finset.erase_subset _ _)) ind)
  have step := mass_erase G hx
  rw [into_degree, restrict_edge_mass G (S.erase x)] at step
  have neighbours : (d : ℤ)*d ≤ ∑ y ∈ S.filter (G.Adj x), (graphDegree G y : ℤ) := by
    have h : (∑ _ ∈ S.filter (G.Adj x), (d : ℤ)) ≤
        ∑ y ∈ S.filter (G.Adj x), (graphDegree G y : ℤ) :=
      Finset.sum_le_sum fun y hy => by exact_mod_cast least y (Finset.mem_filter.mp hy).1
    simpa [cardA, nsmul_eq_mul] using h
  rw [supported_mass supported] at first step
  change (∑ y ∈ S.filter (G.Adj x), (graphDegree G y : ℤ)) + (b d : ℤ) ≤
    graphEdgeCount G at charge
  have third := (Int.add_le_add_right neighbours (b d : ℤ)).trans charge
  unfold graphEdgeCount at *
  have first' : (m*d+1)/2 ≤ G.edgeFinset.card := by
    have h : m*d ≤ 2 * G.edgeFinset.card := by exact_mod_cast first
    omega
  have second' : d+a ≤ G.edgeFinset.card := by omega
  have third' : d*d+b d ≤ G.edgeFinset.card := by exact_mod_cast third
  exact (combine d dcap dlt).trans (max_le first' (max_le second' third'))

/-- Restrict to a smaller remainder without increasing its edge count or
its independence cap. -/
theorem comparisonEdgeFloor_lift_order {C m t f : ℕ} (le : t ≤ m)
    (floor : ComparisonEdgeFloor (N := n) C t f) : ComparisonEdgeFloor (N := n) C m f := by
  intro S F size tf _ cap
  obtain ⟨T,sub,tcard⟩ := Finset.exists_subset_card_eq (size.symm ▸ le)
  have h := restrict_floor_bound floor tcard tf
    (fun R rsub ind => cap R (rsub.trans sub) ind)
  have edges := Finset.card_le_card (SimpleGraph.edgeFinset_mono
    (show restrict F T ≤ F from fun _ _ e => e.1))
  unfold graphEdgeCount at h
  omega

/-- Summing the closed-neighbourhood charges converts the neighbour
degree sums to the second moment of the degrees. A supporting line for
the resulting per-degree terms gives a linear inequality for the edge count. -/
theorem comparison_supporting_line_with_bonus {C m : ℕ} {b : ℕ → ℕ} {slope intercept : ℤ}
    {S : Finset (Fin n)} {G : SimpleGraph (Fin n)} (size : S.card = m) (tf : G.CliqueFree 3)
    (supported : ∀ ⦃x y⦄, G.Adj x y → x ∈ S ∧ y ∈ S)
    (cap : ∀ T : Finset (Fin n), T ⊆ S → G.IsIndepSet (T : Set (Fin n)) → T.card ≤ C)
    (closed : ∀ d, d ≤ C → d < m →
      ComparisonEdgeFloor (N := n) (C-1) (m-d-1) (b d))
    (bonus : Fin n → ℤ)
    (line : ∀ x ∈ S, graphDegree G x ≤ C → graphDegree G x < m →
      slope * (graphDegree G x : ℤ) + intercept + bonus x ≤
        (graphDegree G x : ℤ)*graphDegree G x + b (graphDegree G x)) :
    slope * (2 * graphEdgeCount G) + (m : ℤ) * intercept + (∑ x ∈ S, bonus x) ≤
      (m : ℤ) * graphEdgeCount G := by
  let d (x : Fin n) : ℤ := graphDegree G x
  let f (x : Fin n) : ℤ := b (graphDegree G x)
  have nneigh (x : Fin n) : ((S.filter (G.Adj x)).card : ℤ) = d x := by
    change ((S.filter (G.Adj x)).card : ℤ) = (graphDegree G x : ℤ)
    rw [← into_eq_degree G S supported, into_card]
  have square : (∑ x ∈ S, ∑ y ∈ S.filter (G.Adj x), d y) =
      ∑ x ∈ S, d x * d x := by
    calc
      _ = ∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then d y else 0 := by
        simp only [Finset.sum_filter]
      _ = ∑ y ∈ S, ∑ x ∈ S.filter (G.Adj y), d y := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_filter]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
          rw [G.adj_comm x y]
      _ = _ := Finset.sum_congr rfl fun y _ => by simp [nneigh]
  have sum_degree : (∑ x ∈ S, d x) = 2 * graphEdgeCount G := by
    rw [← supported_mass supported]
    exact Finset.sum_congr rfl fun x _ => (into_eq_degree G S supported x).symm
  have one (x : Fin n) (hx : x ∈ S) := comparison_closed_charge size tf supported cap hx closed
  have charges : (∑ x ∈ S, ((∑ y ∈ S.filter (G.Adj x), d y) + f x)) ≤
      ∑ _ ∈ S, graphEdgeCount G :=
    Finset.sum_le_sum fun x hx => (one x hx).2.2
  have lines : (∑ x ∈ S, (slope * d x + intercept + bonus x)) ≤
      ∑ x ∈ S, (d x * d x + f x) :=
    Finset.sum_le_sum fun x hx => line x hx (one x hx).1 (one x hx).2.1
  simp only [Finset.sum_add_distrib, square, Finset.sum_const, nsmul_eq_mul, size] at charges
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_degree, Finset.sum_const,
    nsmul_eq_mul, size] at lines
  omega

theorem comparison_supporting_line {C m : ℕ} {b : ℕ → ℕ} {slope intercept : ℤ}
    {S : Finset (Fin n)} {G : SimpleGraph (Fin n)} (size : S.card = m) (tf : G.CliqueFree 3)
    (supported : ∀ ⦃x y⦄, G.Adj x y → x ∈ S ∧ y ∈ S)
    (cap : ∀ T : Finset (Fin n), T ⊆ S → G.IsIndepSet (T : Set (Fin n)) → T.card ≤ C)
    (closed : ∀ d, d ≤ C → d < m →
      ComparisonEdgeFloor (N := n) (C-1) (m-d-1) (b d))
    (line : ∀ d, d ≤ C → d < m → slope * (d : ℤ) + intercept ≤ (d : ℤ)*d + b d) :
    slope * (2 * graphEdgeCount G) + (m : ℤ) * intercept ≤ (m : ℤ) * graphEdgeCount G := by
  simpa using comparison_supporting_line_with_bonus size tf supported cap closed (fun _ => 0)
    (fun x _ hc hm => by simpa using line (graphDegree G x) hc hm)

theorem comparisonEdgeFloor_supportingLine {C m f : ℕ} {b : ℕ → ℕ} {slope intercept : ℤ}
    (closed : ∀ d, d ≤ C → d < m →
      ComparisonEdgeFloor (N := n) (C-1) (m-d-1) (b d))
    (line : ∀ d, d ≤ C → d < m → slope * (d : ℤ) + intercept ≤ (d : ℤ)*d + b d)
    (arith : ∀ e : ℕ, slope * (2 * (e : ℤ)) + (m : ℤ)*intercept ≤ (m : ℤ)*e → f ≤ e) :
    ComparisonEdgeFloor (N := n) C m f := by
  intro S G size tf supported cap
  exact arith _ (comparison_supporting_line size tf supported cap closed line)

/-- An elementary order ceiling obtained by removing a closed neighbourhood.
It makes infeasible comparison states explicit in the recurrence. -/
def comparisonOrderCeiling : ℕ → ℕ
  | 0 => 0
  | C+1 => comparisonOrderCeiling C + (C+1) + 1

theorem comparisonEdgeFloor_impossible {C m f : ℕ} (large : comparisonOrderCeiling C < m) :
    ComparisonEdgeFloor (N := n) C m f := by
  induction C generalizing m with
  | zero =>
    intro S F size _ _ cap
    have pos : 0 < S.card := by simpa [comparisonOrderCeiling, size] using large
    obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
    have h := cap {x} (by simpa using hx) (by
      intro y hy z hz ne _
      have hy' : y = x := Finset.mem_singleton.mp hy
      have hz' : z = x := Finset.mem_singleton.mp hz
      exact ne (hy'.trans hz'.symm))
    simp at h
  | succ C ih =>
    apply comparisonEdgeFloor_step (a := 0) (b := fun _ => f) (by omega)
    · intro S F size tf sup bound; exact Nat.zero_le _
    · intro d dc dm
      apply ih
      simp only [comparisonOrderCeiling] at large
      omega
    · intro d _ _
      exact le_trans (by omega : f ≤ d*d+f) (le_trans (le_max_right _ _) (le_max_right _ _))

/-- The recurrence is executable, with arbitrary certified seed floors.
The value at an infeasible state is a finite sentinel; it is certified
vacuously and is not an estimate for a realizable graph. -/
def minDegreeFloor (seed : ℕ → ℕ → ℕ) (C m : ℕ) : ℕ :=
  if hm : m = 0 then seed C 0
  else if comparisonOrderCeiling C < m then max (seed C m) (m*m+1)
  else
    let deleted := minDegreeFloor seed C (m-1)
    let candidates := (List.range (min C (m-1)+1)).map fun d =>
      if comparisonOrderCeiling (C-1) < m-d-1 then m*m+1
      else max ((m*d+1)/2) (max (d+deleted) (d*d+minDegreeFloor seed (C-1) (m-d-1)))
    max (seed C m) (max (m-C) (candidates.foldl min (m*m+1)))
termination_by m
decreasing_by all_goals omega

private theorem foldl_min_le_member (l : List ℕ) (init a : ℕ) (h : a ∈ l) :
    l.foldl min init ≤ a := by
  have le_start (xs : List ℕ) (b : ℕ) : xs.foldl min b ≤ b := by
    induction xs generalizing b with
    | nil => exact le_rfl
    | cons v vs ih => exact (ih (min b v)).trans (min_le_left _ _)
  induction l generalizing init with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact (le_start xs _).trans (min_le_right _ _)
    · exact ih (min init x) h

private theorem comparisonEdgeFloor_max {C m f g : ℕ}
    (hf : ComparisonEdgeFloor (N := n) C m f)
    (hg : ComparisonEdgeFloor (N := n) C m g) :
    ComparisonEdgeFloor (N := n) C m (max f g) :=
  fun S F size tf supp cap => max_le (hf S F size tf supp cap) (hg S F size tf supp cap)

theorem minDegreeFloor_valid (seed : ℕ → ℕ → ℕ)
    (certified : ∀ C m, ComparisonEdgeFloor (N := n) C m (seed C m)) (C m : ℕ) :
    ComparisonEdgeFloor (N := n) C m (minDegreeFloor seed C m) := by
  induction m using Nat.strong_induction_on generalizing C with
  | h m ih =>
    rw [minDegreeFloor]
    split
    · rename_i e
      subst m
      exact certified C 0
    split
    · exact comparisonEdgeFloor_impossible (by assumption)
    apply comparisonEdgeFloor_max (certified C m)
    apply comparisonEdgeFloor_max (comparisonEdgeFloor_sub n C m)
    let b (d : ℕ) := if comparisonOrderCeiling (C-1) < m-d-1 then
      m*m+1 else minDegreeFloor seed (C-1) (m-d-1)
    apply comparisonEdgeFloor_step (a := minDegreeFloor seed C (m-1)) (b := b) (by omega)
    · exact ih _ (by omega) C
    · intro d _ _
      unfold b
      split
      · exact comparisonEdgeFloor_impossible (by assumption)
      · exact ih _ (by omega) (C-1)
    · intro d dc dm
      calc
        _ ≤ (if comparisonOrderCeiling (C-1) < m-d-1 then m*m+1 else
            max ((m*d+1)/2) (max (d+minDegreeFloor seed C (m-1))
              (d*d+minDegreeFloor seed (C-1) (m-d-1)))) := by
          apply foldl_min_le_member
          exact List.mem_map.mpr ⟨d,List.mem_range.mpr (by omega),rfl⟩
        _ ≤ _ := by
          by_cases h : comparisonOrderCeiling (C-1) < m-d-1
          · simp only [h, if_true, b]
            exact (show m*m+1 ≤ d*d+(m*m+1) by omega).trans
              ((le_max_right _ _).trans (le_max_right _ _))
          · simp only [h, if_false, b, le_refl]

/-- A zero seed always certifies the recurrence. -/
theorem minDegreeFloor_zero_valid (C m : ℕ) :
    ComparisonEdgeFloor (N := n) C m (minDegreeFloor (fun _ _ => 0) C m) :=
  minDegreeFloor_valid _ (fun _ _ _ _ _ _ _ _ => Nat.zero_le _) C m

end PaidDeletion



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

namespace PaidDeletion

theorem sign_link {n : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n}
    (stop : NoSigning G) (nonempty : ∃ y, (markedGraph G).Adj x y)
    (colour : Fin n → Bool)
    (proper : ∀ i j, (markedGraph G).Adj x i → (markedGraph G).Adj x j →
      G.Adj i j → colour i ≠ colour j) : False := by
  classical
  let M := markedGraph G
  let s (i j : Fin n) : Option Bool :=
    if M.Adj i j then
      if i = x then some (colour j) else if j = x then some (colour i) else none
    else none
  have sym (i j) : s i j = s j i := by
    have eq := M.adj_comm i j
    simp only [s, ← eq]
    by_cases hi : i = x <;> by_cases hj : j = x <;> simp [hi, hj]
  have inc (i) (h : M.Adj x i) : s x i = some (colour i) := by simp [s, h]
  have spokes {i j} (xi : G.Adj x i) (xj : G.Adj x j) (ij : G.Adj i j) :
      M.Adj x i ∧ M.Adj x j := ⟨⟨xi, j, xj.symm, ij.symm⟩, ⟨xj, i, xi.symm, ij⟩⟩
  have signs {i j} (xi : G.Adj x i) (xj : G.Adj x j) (ij : G.Adj i j) (b : Bool) :
      s x i = some b ∨ s x j = some b := by
    obtain ⟨a, d⟩ := spokes xi xj ij
    have ne := proper i j a d ij
    rw [inc i a, inc j d]
    cases hi : colour i <;> cases hj : colour j <;> cases b <;> simp_all
  have bareOK (i j) (h : graphBare G i j) : s i j ≠ some false := by
    have no : ¬ M.Adj i j := fun e => h.2 e.2
    simp [s, no]
  have triangles (i j k) (ij : G.Adj i j) (ik : G.Adj i k) (jk : G.Adj j k) :
      triangleHasColor s false i j k ↔ triangleHasColor s true i j k := by
    by_cases hi : i = x
    · subst i
      exact iff_of_true ((signs ij ik jk false).elim Or.inl (fun e => Or.inr (Or.inl e)))
        ((signs ij ik jk true).elim Or.inl (fun e => Or.inr (Or.inl e)))
    by_cases hj : j = x
    · subst j
      have has (b : Bool) : triangleHasColor s b i x k :=
        (signs ij.symm jk ik b).elim (fun e => Or.inl ((sym i x).trans e))
          (fun e => Or.inr (Or.inr e))
      exact iff_of_true (has false) (has true)
    by_cases hk : k = x
    · subst k
      have has (b : Bool) : triangleHasColor s b i j x :=
        (signs ik.symm jk.symm ij b).elim (fun e => Or.inr (Or.inl ((sym i x).trans e)))
          (fun e => Or.inr (Or.inr ((sym j x).trans e)))
      exact iff_of_true (has false) (has true)
    simp [triangleHasColor, s, hi, hj, hk]
  obtain ⟨y, xy, z, zx, zy⟩ := nonempty
  apply stop s sym bareOK triangles
  exact (signs xy zx.symm zy.symm false).elim
    (fun e => ⟨x,y,z,xy,zx.symm,zy.symm,e⟩)
    (fun e => ⟨x,z,y,zx.symm,xy,zy,e⟩)

theorem no_star {n : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n} {r : ℕ}
    (stop : NoSigning G) (ret : Retains G x r) :
    r + 1 ≠ graphDegree (markedGraph G) x := by
  classical
  intro eq
  obtain ⟨I, size, sub, ind⟩ := ret
  let M := Finset.univ.filter ((markedGraph G).Adj x)
  let A := Finset.univ.filter I
  have hsub : A ⊆ M := by
    intro y hy
    simpa [M] using sub y (by simpa [A] using hy)
  have hcard : (M \ A).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub]
    have hm : M.card = graphDegree (markedGraph G) x := rfl
    have ha : A.card = gcount I := rfl
    omega
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
  have zm : (markedGraph G).Adj x z := by
    have : z ∈ M \ A := by simp [hz]
    simpa [M] using (Finset.mem_sdiff.mp this).1
  apply sign_link stop ⟨z, zm⟩ (fun y => decide (I y))
  intro i j xi xj ij
  have outside (y) (xy : (markedGraph G).Adj x y) (hy : ¬ I y) : y = z := by
    have : y ∈ M \ A := by simp [M, A, xy, hy]
    simpa [hz] using this
  by_cases hi : I i
  · have hj : ¬ I j := fun h => ind hi h ij
    simp [hi, hj]
  by_cases hj : I j
  · simp [hi, hj]
  exact (ij.ne ((outside i xi hi).trans (outside j xj hj).symm)).elim

theorem no_leaf {n : ℕ} {G : SimpleGraph (Fin n)} (stop : NoSigning G) (x : Fin n) :
    graphDegree (markedGraph G) x ≠ 2 := by
  classical
  intro eq
  have nonempty : (Finset.univ.filter ((markedGraph G).Adj x)).Nonempty :=
    Finset.card_pos.mp (by change 0 < graphDegree (markedGraph G) x; omega)
  obtain ⟨y, hy⟩ := nonempty
  have ret : Retains G x 1 := by
    refine ⟨(· = y), ?_, ?_, ?_⟩
    · change (graphSupport (fun z : Fin n => z = y)).card = 1
      have eqS : graphSupport (fun z : Fin n => z = y) = {y} := by
        ext z
        simp [graphSupport]
      rw [eqS]
      simp
    · rintro _ rfl
      exact (Finset.mem_filter.mp hy).2
    · rintro _ _ rfl rfl e
      exact G.irrefl e
  exact no_star stop ret eq.symm

theorem degree_partition {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n) :
    graphDegree G x = graphDegree (bare G) x + graphDegree (markedGraph G) x := by
  classical
  have point (y : Fin n) : incidence G x y =
      incidence (bare G) x y + incidence (markedGraph G) x y := by
    by_cases e : G.Adj x y <;> by_cases t : ∃ z, G.Adj z x ∧ G.Adj z y <;>
      simp [incidence, bare, graphBare, markedGraph, e, t]
  have row : (∑ y : Fin n, incidence G x y) =
      ∑ y : Fin n, (incidence (bare G) x y + incidence (markedGraph G) x y) :=
    Finset.sum_congr rfl fun y _ => point y
  rw [Finset.sum_add_distrib] at row
  change into G Finset.univ x = into (bare G) Finset.univ x +
    into (markedGraph G) Finset.univ x at row
  simp only [into_card] at row
  exact_mod_cast row

theorem saving_identity {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n → ℕ) :
    saving G r = ∑ x : Fin n,
      (3 * (if r x + 1 = graphDegree (markedGraph G) x
          then ((graphDegree (markedGraph G) x - 3 : ℕ) : ℤ) else 0) +
        (if graphDegree (markedGraph G) x = 2 then 2 else 0)) := by
  unfold saving residual widthScore
  rw [mass_univ, mass_univ]
  simp only [twice, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have part := degree_partition G x
  have h : graphDegree G x - graphDegree (bare G) x = graphDegree (markedGraph G) x := by omega
  unfold Erdos151.Order67.LowerPrices.width
  simp only [h]
  omega

theorem saving_zero {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n → ℕ}
    (stop : NoSigning G) (ret : ∀ x, Retains G x (r x)) : saving G r = 0 := by
  simp [saving_identity, fun x => no_star stop (ret x), no_leaf stop]

theorem reduced_terminal_width {n : ℕ} {G : SimpleGraph (Fin n)} {r : Fin n → ℕ}
    {L : Links G r} (ret : Retained L) (stop : NoSigning G)
    {P : Finset (Fin n)} {c j p a}
    (good : GoodColouring (restrict (markedGraph G) P) c) (w : Walk G j P p a) :
    GeneralAllowance.TerminalWidth (widthScore G r)
      (GeneralAllowance.graphEdgeCount (side (untrimmed good) false))
      (GeneralAllowance.graphEdgeCount (side (untrimmed good) true)) p := by
  apply terminal_width_of_credit good w
  rw [saving_zero stop ret.retains]
  have := (accounting w).2.2.1
  omega

end PaidDeletion

namespace PaidDeletion

variable {n : ℕ} {G : SimpleGraph (Fin n)} {P : Finset (Fin n)}

noncomputable def extraAt (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x : Fin n) : ℤ :=
  into (markedGraph G) (liveSet G P) x - 8

noncomputable def slackAt (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) (x : Fin n) : ℤ :=
  (safeSetCap n : ℤ) - into (bare G) P x - into (markedGraph G) (liveSet G P) x

noncomputable def liveDebt (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) : ℤ :=
  ∑ x ∈ liveSet G P, ((safeSetCap n : ℤ) - 8 - into (bare G) P x)

theorem liveDebt_root : liveDebt G Finset.univ = graphDebt G (active G) := by
  unfold liveDebt graphDebt graphContactDebtAt
  have eq : liveSet G Finset.univ = Finset.univ.filter (active G) := by
    ext x
    simp [liveSet_univ]
  rw [eq, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  simp only [into_card, graphBareDegree]
  rfl

theorem payAt_eq_slack (x : Fin n) :
    payAt G P x = 4 * (safeSetCap n : ℤ) - 16 - 4 * slackAt G P x - 2 * extraAt G P x := by
  unfold payAt slackAt extraAt
  omega

theorem slack_nonneg (h4 : G.CliqueFree 4) (cap : graphCap G (safeSetCap n)) (x : Fin n) :
    0 ≤ slackAt G P x := by
  have b := into_mono (bare G) (Finset.subset_univ P) x
  have m := into_mono (markedGraph G) (Finset.subset_univ (liveSet G P)) x
  rw [into_card (bare G) Finset.univ] at b
  rw [into_card (markedGraph G) Finset.univ] at m
  have d := degree_partition G x
  have capD := graphDegree_le_of_cap h4 cap x
  change into (bare G) P x ≤ (graphDegree (bare G) x : ℤ) at b
  change into (markedGraph G) (liveSet G P) x ≤
    (graphDegree (markedGraph G) x : ℤ) at m
  unfold slackAt
  omega

theorem slack_sum : (∑ y ∈ liveSet G P, slackAt G P y) = liveDebt G P - energy G P := by
  have point (y : Fin n) : slackAt G P y =
      ((safeSetCap n : ℤ) - 8 - into (bare G) P y) -
        (into (markedGraph G) (liveSet G P) y - 8) := by unfold slackAt; omega
  unfold liveDebt
  rw [energy_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => point y

theorem choose_min_slack (nonempty : (liveSet G P).Nonempty) :
    ∃ x ∈ liveSet G P, ((liveSet G P).card : ℤ) * slackAt G P x ≤
      liveDebt G P - energy G P := by
  obtain ⟨x,hx,least⟩ := Finset.exists_min_image _ (slackAt G P) nonempty
  refine ⟨x,hx,?_⟩
  have h' : (∑ _ ∈ liveSet G P, slackAt G P x) ≤
      ∑ y ∈ liveSet G P, slackAt G P y := Finset.sum_le_sum fun y hy => least y hy
  simpa [slack_sum, nsmul_eq_mul] using h'

theorem liveDebt_erase (h4 : G.CliqueFree 4) (cap : graphCap G (safeSetCap n))
    {x : Fin n} (hx : Live G P x) :
    liveDebt G (P.erase x) ≤ liveDebt G P + ((safeSetCap n : ℤ) - 8) -
      2 * (((safeSetCap n : ℤ) - 8) - into (bare G) P x) := by
  let U := liveSet G P
  let S := liveSet G (P.erase x)
  let d (v : Fin n) := (safeSetCap n : ℤ) - 8 - into (bare G) P v
  have liveX : x ∈ U := Finset.mem_filter.mpr ⟨hx.mem,hx⟩
  have sub : S ⊆ U.erase x := by
    intro v hv
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).1,
      liveSet_subset (Finset.erase_subset x P) hv⟩
  have old_nonneg {v} (hv : v ∈ U) : 0 ≤ d v := by
    have s := slack_nonneg (P := P) h4 cap v
    have e := live_weight_nonneg h4 hv
    unfold slackAt at s
    dsimp [d]
    omega
  have dsum : (∑ v ∈ S, d v) ≤ ∑ v ∈ U.erase x, d v :=
    Finset.sum_le_sum_of_subset_of_nonneg sub fun v hv _ => old_nonneg (Finset.mem_of_mem_erase hv)
  have inc : (∑ v ∈ S, incidence (bare G) x v) ≤ into (bare G) P x :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => Finset.mem_of_mem_erase
      (Finset.mem_filter.mp hv).1) (fun v _ _ => by unfold incidence; split <;> omega)
  have row (v : Fin n) : (safeSetCap n : ℤ) - 8 - into (bare G) (P.erase x) v =
      d v + incidence (bare G) x v := by
    have split : into (bare G) (P.erase x) v + incidence (bare G) v x =
        into (bare G) P v := Finset.sum_erase_add P _ hx.mem
    have sym : incidence (bare G) v x = incidence (bare G) x v := by
      simp only [incidence, (bare G).adj_comm v x]
    rw [sym] at split
    dsimp [d]
    omega
  have decomp := Finset.sum_erase_add U d liveX
  change (∑ v ∈ S, ((safeSetCap n : ℤ) - 8 - into (bare G) (P.erase x) v)) ≤
    (∑ v ∈ U, d v) + _ - _
  simp only [row, Finset.sum_add_distrib]
  dsimp [d] at decomp
  change (∑ v ∈ U.erase x, d v) + _ = (∑ v ∈ U, d v) at decomp
  omega

theorem liveSet_nonempty_of_bad (bad : ¬ GraphColourable (restrict (markedGraph G) P)) :
    (liveSet G P).Nonempty := by
  obtain ⟨x,hx⟩ := exists_live_of_bad bad
  exact ⟨x,Finset.mem_filter.mpr ⟨hx.mem,hx⟩⟩

theorem liveSet_card_step {x : Fin n} (hx : Live G P x) :
    (liveSet G (P.erase x)).card + 1 ≤ (liveSet G P).card := by
  have mem : x ∈ liveSet G P := Finset.mem_filter.mpr ⟨hx.mem,hx⟩
  have sub : liveSet G (P.erase x) ⊆ (liveSet G P).erase x := by
    intro v hv
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).1,
      liveSet_subset (Finset.erase_subset x P) hv⟩
  have := Finset.card_le_card sub
  have := Finset.card_erase_add_one mem
  omega

/-- If the live cardinality drops by one, the deleted vertex is the
only lost live vertex. -/
theorem liveSet_erase_of_card_eq {x : Fin n} (hx : Live G P x)
    (card : (liveSet G (P.erase x)).card + 1 = (liveSet G P).card) :
    liveSet G (P.erase x) = (liveSet G P).erase x := by
  have mem : x ∈ liveSet G P := Finset.mem_filter.mpr ⟨hx.mem, hx⟩
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).1,
      liveSet_subset (Finset.erase_subset x P) hv⟩
  · have := Finset.card_erase_add_one mem
    omega

/-- A singleton loss charges the selected vertex's excess twice,
once in its lost weight and once in the cut. -/
theorem energy_erase_singleton {x : Fin n} (hx : Live G P x)
    (card : (liveSet G (P.erase x)).card + 1 = (liveSet G P).card) :
    energy G P - energy G (P.erase x) = 8 + 2 * extraAt G P x := by
  have mem : x ∈ liveSet G P := Finset.mem_filter.mpr ⟨hx.mem, hx⟩
  have lost : liveSet G P \ liveSet G (P.erase x) = {x} := by
    rw [liveSet_erase_of_card_eq hx card]
    ext y
    by_cases h : y = x
    · subst y
      simp [mem]
    · simp [h]
  have cut : cutMass (markedGraph G) (liveSet G (P.erase x)) {x} =
      into (markedGraph G) (liveSet G P) x := by
    unfold cutMass into
    simp only [Finset.sum_singleton]
    rw [liveSet_erase_of_card_eq hx card]
    calc
      (∑ y ∈ (liveSet G P).erase x, incidence (markedGraph G) y x) =
          ∑ y ∈ (liveSet G P).erase x, incidence (markedGraph G) x y := by
        apply Finset.sum_congr rfl
        intro y _
        unfold incidence
        rw [(markedGraph G).adj_comm]
      _ = ∑ y ∈ liveSet G P, incidence (markedGraph G) x y := by
        have h := Finset.sum_erase_add (s := liveSet G P)
          (f := incidence (markedGraph G) x) mem
        simpa [incidence] using h
  rw [energy_drop (Finset.erase_subset x P)]
  unfold lostWeight
  rw [lost, Finset.sum_singleton, cut]
  unfold extraAt
  omega

/-- Every prefix spends at least one live vertex per deletion. -/
theorem Walk.live_depth_bound {j p a} (w : Walk G j P p a) :
    (liveSet G P).card + j ≤ (liveSet G Finset.univ).card := by
  induction w with
  | root => simp
  | step _ hx ih =>
      have := liveSet_card_step hx
      omega

/-- The energy above the final witness and the mandatory eight units per
step is exactly twice the cumulative selected excess. -/
theorem Walk.saturated_energy {j p a} (w : Walk G j P p a)
    (h4 : G.CliqueFree 4)
    (sat : (liveSet G P).card + j = (liveSet G Finset.univ).card) :
    ∃ excess : ℤ, 0 ≤ excess ∧
      exc (J G) = energy G P + 8 * (j : ℤ) + 2 * excess := by
  induction w with
  | root => exact ⟨0, le_rfl, by simp [energy_root]⟩
  | @step j P p a x prev hx ih =>
      have shrink := liveSet_card_step hx
      have before := prev.live_depth_bound
      obtain ⟨e, e0, eq⟩ := ih (by omega)
      have drop := energy_erase_singleton hx (by omega)
      have nonneg : 0 ≤ extraAt G P x :=
        live_weight_nonneg h4 (Finset.mem_filter.mpr ⟨hx.mem, hx⟩)
      exact ⟨e + extraAt G P x, add_nonneg e0 nonneg, by omega⟩

/-- When a nonterminal prefix leaves only room for the witness-order
floor, every surviving witness has precisely that order. -/
theorem Walk.saturated_witness_order {j p a q} (w : Walk G j P p a)
    (size : (liveSet G Finset.univ).card ≤ q + j) (floor : OrderFloor G q)
    {Q : SimpleGraph (Fin n)} (witness : Witness G Q)
    (inside : ∀ x ∈ Q.support, x ∈ P) :
    order Q = q ∧ (liveSet G P).card = q ∧
      (liveSet G P).card + j = (liveSet G Finset.univ).card := by
  have ord : order Q ≤ (liveSet G P).card := by
    unfold order gcount graphSupport
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_filter.mpr ⟨inside x hx, Q, witness, inside, hx⟩
  have lo := floor Q witness
  have hi := w.live_depth_bound
  omega

/-- A paid walk whose selected vertex minimizes graph-defined slack at every step. -/
inductive LeastSlackWalk (G : SimpleGraph (Fin n)) : ℕ → Finset (Fin n) → ℤ → ℤ → Prop where
  | root : LeastSlackWalk G 0 Finset.univ 0 0
  | step {j P p a x} : LeastSlackWalk G j P p a → Live G P x →
      (∀ y ∈ liveSet G P, slackAt G P x ≤ slackAt G P y) →
      LeastSlackWalk G (j + 1) (P.erase x) (p + payAt G P x) (a + creditAt G P x)

theorem LeastSlackWalk.walk {j p a} (w : LeastSlackWalk G j P p a) : Walk G j P p a := by
  induction w with
  | root => exact Walk.root
  | step _ h _ ih => exact ih.step h

/-- Along a saturated least-slack prefix, the exact energy drop
cancels the selected excess in the slack-budget update. -/
theorem LeastSlackWalk.saturated_allowance {j p a q k}
    (w : LeastSlackWalk G j P p a) (h4 : G.CliqueFree 4)
    (cap : graphCap G (safeSetCap n)) (qPos : 0 < q)
    (sat : (liveSet G P).card + j = (liveSet G Finset.univ).card)
    (room : q + k ≤ (liveSet G P).card) :
    ∃ s : ℤ, 0 ≤ s ∧
      p + exc (J G) = (4 * (safeSetCap n : ℤ) - 8) * (j : ℤ) + energy G P - 4 * s ∧
      2 * s + GeneralAllowance.allowanceAt (safeSetCap n) q k
        (liveDebt G P - energy G P) ≤
        GeneralAllowance.allowanceAt (safeSetCap n) q (j+k)
          (graphDebt G (active G) - exc (J G)) := by
  induction w generalizing k with
  | root =>
      refine ⟨0, le_rfl, ?_, ?_⟩
      · simp [energy_root]
      · simp [energy_root, liveDebt_root]
  | @step j P p a x prev hx least ih =>
      have shrink := liveSet_card_step hx
      have before := prev.walk.live_depth_bound
      obtain ⟨s, s0, paid, allowance⟩ :=
        ih (k := k+1) (by omega) (by omega)
      have drop := energy_erase_singleton hx (by omega)
      have debt := liveDebt_erase h4 cap hx
      have step := payAt_eq_slack (G := G) (P := P) x
      let l := slackAt G P x
      let g := liveDebt G P - energy G P
      have l0 : 0 ≤ l := slack_nonneg h4 cap x
      have average : ((liveSet G P).card : ℤ) * l ≤ g := by
        have sum : (∑ _ ∈ liveSet G P, l) ≤ ∑ y ∈ liveSet G P, slackAt G P y :=
          Finset.sum_le_sum fun y hy => least y hy
        simpa [slack_sum, nsmul_eq_mul, g] using sum
      have picked : l ≤ g / ((q + 1 + k) : ℤ) := by
        apply (Int.le_ediv_iff_mul_le (by omega)).mpr
        rw [Int.mul_comm]
        exact (Int.mul_le_mul_of_nonneg_right (by omega) l0).trans average
      have gap : liveDebt G (P.erase x) - energy G (P.erase x) ≤
          g + (safeSetCap n : ℤ) - 2*l := by
        dsimp [g, l]
        unfold slackAt extraAt at *
        omega
      have advance := (Int.add_le_add_left
        (GeneralAllowance.allowanceAt_mono (safeSetCap n) q qPos k _ _ gap) (2*l)).trans
        (GeneralAllowance.allowanceAt_step (safeSetCap n) q qPos k g l picked)
      refine ⟨s+l, add_nonneg s0 l0, ?_, ?_⟩
      · rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
        dsimp [l]
        omega
      · rw [show j + 1 + k = j + (k + 1) by omega]
        dsimp [g] at advance
        omega

/-- Payment on an actual saturated prefix followed by a live final
deletion. This retains the preterminal energy in the lower bound. -/
theorem LeastSlackWalk.saturated_final_payment {j p a q x}
    (w : LeastSlackWalk G j P p a) (h4 : G.CliqueFree 4)
    (cap : graphCap G (safeSetCap n)) (cap8 : 8 ≤ safeSetCap n) (qPos : 0 < q)
    (sat : (liveSet G P).card + j = (liveSet G Finset.univ).card)
    (room : q ≤ (liveSet G P).card) (hx : Live G P x)
    (least : ∀ y ∈ liveSet G P, slackAt G P x ≤ slackAt G P y) :
    (4 * (safeSetCap n : ℤ) - 16) * ((j : ℤ)+1) + 8*(j : ℤ) +
      energy G P - exc (J G) -
      2 * GeneralAllowance.allowanceAt (safeSetCap n) q j
        (graphDebt G (active G) - exc (J G)) ≤ p + payAt G P x := by
  obtain ⟨s, _, paid, budget⟩ := w.saturated_allowance h4 cap qPos sat (k := 0) (by simpa)
  let l := slackAt G P x
  let g := liveDebt G P - energy G P
  have l0 : 0 ≤ l := slack_nonneg h4 cap x
  have avg : ((liveSet G P).card : ℤ) * l ≤ g := by
    have sum : (∑ _ ∈ liveSet G P, l) ≤ ∑ y ∈ liveSet G P, slackAt G P y :=
      Finset.sum_le_sum fun y hy => least y hy
    simpa [slack_sum, nsmul_eq_mul, g] using sum
  have pick : l ≤ g / (q : ℤ) := by
    apply (Int.le_ediv_iff_mul_le (by omega)).mpr
    rw [Int.mul_comm]
    exact (Int.mul_le_mul_of_nonneg_right (by omega) l0).trans avg
  rw [GeneralAllowance.allowanceAt, Nat.cast_sub cap8, Nat.add_zero] at budget
  have base := into_nonneg (bare G) P x
  have step := payAt_eq_slack (G := G) (P := P) x
  rw [mul_add, mul_one]
  have lead : (4 * (safeSetCap n : Int) - 16) * (j : Int) + 8 * (j : Int) =
      (4 * (safeSetCap n : Int) - 8) * (j : Int) := by ring
  dsimp [g, l] at pick
  unfold slackAt at pick
  unfold slackAt extraAt at step
  omega

/-- Each live vertex has a supporting witness that either meets the next
live set or pays its own degree price. The latter permits a wholly lost
witness without imposing a cap-sized excess floor. -/
def LocalDegreePrice (G : SimpleGraph (Fin n)) : Prop :=
  ∀ ⦃P : Finset (Fin n)⦄ ⦃x : Fin n⦄, Live G P x →
    ∃ Q, Witness G Q ∧ (∀ v ∈ Q.support, v ∈ P) ∧ x ∈ Q.support ∧
      ((∃ v, v ∈ Q.support ∧ v ∈ liveSet G (P.erase x)) ∨
        (graphDegree Q x : ℤ) ≤ exc Q)

theorem localDegreePrice_of_cap_floor (h4 : G.CliqueFree 4) {C : ℕ} (cap : graphCap G C)
    (floor : ∀ Q, Witness G Q → (C : ℤ) ≤ exc Q) : LocalDegreePrice G := by
  intro P x hx
  obtain ⟨Q,w,inside,hit⟩ := hx
  have d : graphDegree Q x ≤ graphDegree G x := by
    apply Finset.card_le_card
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, (w.1 (Finset.mem_filter.mp hy).2).1⟩
  have bound := graphDegree_le_of_cap h4 cap x
  have excess := floor Q w
  exact ⟨Q,w,inside,hit,Or.inr (by omega)⟩

theorem localDegreePrice_of_defaultFacts
    (facts : Facts G (defaultParams n)) (cap18 : safeSetCap n ≤ 18) : LocalDegreePrice G := by
  apply localDegreePrice_of_cap_floor facts.free facts.safeCap
  intro Q w
  have h : (18 : ℤ) ≤ exc Q := facts.individual Q w
  omega

/-- Backwards allowance bound for a suffix chosen by least slack. The
witness-order and witness-excess floors are explicit graph hypotheses. -/
theorem leastSlack_paid_suffix_at_floor
    (h4 : G.CliqueFree 4) (cap : graphCap G (safeSetCap n))
    (cap8 : 8 ≤ safeSetCap n) {qFloor : ℕ} (qPos : 0 < qFloor)
    (orderFloor : OrderFloor G qFloor)
    (degreePrice : LocalDegreePrice G) {β : ℤ}
    (excessFloor : ∀ Q, Witness G Q → β ≤ exc Q)
    {P : Finset (Fin n)} {j p a} (w : LeastSlackWalk G j P p a)
    (bad : ¬ GraphColourable (restrict (markedGraph G) P)) :
    ∃ k S u v b, LeastSlackWalk G (j + (k + 1)) S u v ∧
      GraphColourable (restrict (markedGraph G) S) ∧
      qFloor + k ≤ (liveSet G P).card ∧
      β + 8 * (k : ℤ) ≤ b ∧ b ≤ energy G P ∧ b ≤ liveDebt G P ∧
      p + (4 * (safeSetCap n : ℤ) - 16) * ((k : ℤ) + 1) -
        2 * (b - (β + 8 * (k : ℤ))) -
        2 * GeneralAllowance.allowanceAt (safeSetCap n) qFloor k (liveDebt G P - b) ≤ u := by
  let C : ℤ := safeSetCap n
  let D := liveDebt G P
  obtain ⟨x, xmem, least⟩ := Finset.exists_min_image (liveSet G P)
    (slackAt G P) (liveSet_nonempty_of_bad bad)
  have hx := (Finset.mem_filter.mp xmem).2
  let s := slackAt G P x
  let e := extraAt G P x
  have s0 : 0 ≤ s := slack_nonneg h4 cap x
  have e0 : 0 ≤ e := live_weight_nonneg h4 xmem
  have se : s + e ≤ C - 8 := by
    have h := into_nonneg (bare G) P x
    dsimp [s,e,C,slackAt,extraAt]
    omega
  have avg : ((liveSet G P).card : ℤ) * s ≤ D - energy G P := by
    have h : (∑ _ ∈ liveSet G P, s) ≤ ∑ y ∈ liveSet G P, slackAt G P y :=
      Finset.sum_le_sum fun y hy => least y hy
    simpa [slack_sum, nsmul_eq_mul, D] using h
  have pick (m : ℤ) (pos : 0 < m) (size : m ≤ (liveSet G P).card)
      (b : ℤ) (low : b ≤ energy G P) : s ≤ (D - b) / m := by
    apply (Int.le_ediv_iff_mul_le pos).mpr
    rw [Int.mul_comm]
    have := Int.mul_le_mul_of_nonneg_right size s0
    omega
  have edebt : energy G P ≤ D := by
    have := Int.mul_nonneg (show 0 ≤ ((liveSet G P).card : ℤ) by omega) s0
    omega
  have pay : payAt G P x = 4 * C - 16 - 4 * s - 2 * e := payAt_eq_slack x
  have next := w.step hx least
  by_cases good : GraphColourable (restrict (markedGraph G) (P.erase x))
  · obtain ⟨Q,q,inside,_⟩ := hx
    have ord : order Q ≤ (liveSet G P).card := by
      unfold order gcount graphSupport
      apply Finset.card_le_card
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have h : y ∈ Q.support := hy
      exact Finset.mem_filter.mpr ⟨inside y h,Q,q,inside,h⟩
    have sz := (orderFloor Q q).trans ord
    have energyβ := (excessFloor Q q).trans (energy_contains h4 q inside)
    have chosen := pick (qFloor : ℤ) (by exact_mod_cast qPos) (by exact_mod_cast sz) β energyβ
    refine ⟨0,_,_,_,β,next,good,by simpa using sz,by simp,energyβ,
      energyβ.trans edebt,?_⟩
    rw [GeneralAllowance.allowanceAt, Nat.cast_sub cap8]
    simp only [Nat.cast_zero, zero_add, mul_zero, add_zero, mul_one, sub_self, sub_zero]
    change p + (4 * C - 16) - 2 * (C - 8 + (D - β) / (qFloor : ℤ))
      ≤ p + payAt G P x
    omega
  · obtain ⟨k,S,u,v,b,walk,terminal,sz,base,low,_,paid⟩ :=
      leastSlack_paid_suffix_at_floor h4 cap cap8 qPos orderFloor degreePrice excessFloor next good
    let B := b + 8 + e
    obtain ⟨Q, wQ, insideQ, hitQ, priceQ⟩ := degreePrice hx
    have drop : energy G (P.erase x) + 8 + e ≤ energy G P :=
      priceQ.elim (energy_erase_with_extra h4 wQ insideQ hitQ)
        (energy_erase_of_degree_price h4 wQ insideQ hitQ)
    have new : B ≤ energy G P := by dsimp [B]; omega
    have shrink := liveSet_card_step hx
    have size : qFloor + (k + 1) ≤ (liveSet G P).card := by omega
    have chosen := pick (qFloor + 1 + k : ℕ)
      (by omega)
      (by exact_mod_cast (show
        qFloor + 1 + k ≤ (liveSet G P).card by omega)) B new
    have debt := liveDebt_erase h4 cap hx
    have gap : liveDebt G (P.erase x) - b ≤ D - B + C - 2*s := by
      have eq : D - B + C - 2*s = D - b - (C - 8) + 2 * into (bare G) P x + e := by
        dsimp [B,C,s,e,slackAt,extraAt]
        omega
      rw [eq]
      change liveDebt G (P.erase x) ≤ D + (C - 8) -
        2 * ((C - 8) - into (bare G) P x) at debt
      omega
    have slope := Int.le_trans
      (Int.add_le_add_left (GeneralAllowance.allowanceAt_mono (safeSetCap n) qFloor qPos k _ _ gap) (2*s))
      (GeneralAllowance.allowanceAt_step (safeSetCap n) qFloor qPos k (D-B) s chosen)
    rw [show j + 1 + (k + 1) = j + (k + 1 + 1) by omega] at walk
    refine ⟨k+1,S,u,v,B,walk,terminal,size,?_,new,new.trans edebt,?_⟩
    · dsimp [B]
      omega
    · push_cast
      have lead : (4 * C - 16) * ((k : ℤ) + 1 + 1) =
          (4 * C - 16) * ((k : ℤ) + 1) + (4 * C - 16) := by rw [Int.mul_add, mul_one]
      change p + (4 * C - 16) * ((k : ℤ) + 1 + 1) -
        2 * (B - (β + 8 * ((k : ℤ) + 1))) -
        2 * GeneralAllowance.allowanceAt (safeSetCap n) qFloor (k+1) (D-B) ≤ u
      rw [lead]
      change p + payAt G P x + (4 * C - 16) * ((k : ℤ) + 1) -
        2 * (b - (β + 8 * (k : ℤ))) -
        2 * GeneralAllowance.allowanceAt (safeSetCap n) qFloor k (liveDebt G (P.erase x) - b) ≤ u at paid
      have baseShift : B - (β + 8 * ((k : ℤ) + 1)) = b - (β + 8 * (k : ℤ)) + e := by
        dsimp [B]
        omega
      rw [baseShift]
      omega
termination_by (liveSet G P).card
decreasing_by have := liveSet_card_step hx; omega

/-- The suffix bound at the root uses the same active debt as the contact
price layer. The resulting payment is for an actual terminal walk. -/
theorem leastSlack_paid_walk_at_floor
    (h4 : G.CliqueFree 4) (cap : graphCap G (safeSetCap n))
    (cap8 : 8 ≤ safeSetCap n) {qFloor : ℕ} (qPos : 0 < qFloor)
    (orderFloor : OrderFloor G qFloor)
    (degreePrice : LocalDegreePrice G) {β : ℤ}
    (excessFloor : ∀ Q, Witness G Q → β ≤ exc Q)
    (bad : ¬ Erdos151.General.Colourable G) :
    ∃ k S p a b, LeastSlackWalk G (k+1) S p a ∧
      GraphColourable (restrict (markedGraph G) S) ∧
      qFloor + k ≤ supportSize G ∧
      β + 8 * (k : ℤ) ≤ b ∧ b ≤ exc (J G) ∧ b ≤ graphDebt G (active G) ∧
      (4 * (safeSetCap n : ℤ) - 16) * ((k : ℤ) + 1) -
        2 * (b - (β + 8 * (k : ℤ))) -
        2 * GeneralAllowance.allowanceAt (safeSetCap n) qFloor k (graphDebt G (active G) - b) ≤ p := by
  have start : ¬ GraphColourable (restrict (markedGraph G) Finset.univ) := by
    rintro ⟨c,sym,good⟩
    exact bad ⟨c,sym,fun _ _ _ xy yz zx => good _ _ _
      ⟨xy,Finset.mem_univ _,Finset.mem_univ _⟩
      ⟨yz,Finset.mem_univ _,Finset.mem_univ _⟩
      ⟨zx,Finset.mem_univ _,Finset.mem_univ _⟩⟩
  have card : (liveSet G Finset.univ).card = supportSize G := by
    unfold supportSize gcount graphSupport
    congr 1
    ext x
    simp [liveSet_univ]
  simpa only [Nat.zero_add, Int.zero_add, card, energy_root, liveDebt_root] using
    (leastSlack_paid_suffix_at_floor h4 cap cap8 qPos orderFloor degreePrice excessFloor
      (LeastSlackWalk.root (G := G)) start)

theorem leastSlack_paid_suffix
    (h4 : G.CliqueFree 4) (cap : graphCap G (safeSetCap n))
    (hn : 14 ≤ n) (cap8 : 8 ≤ safeSetCap n)
    (orderFloor : OrderFloor G (GeneralAllowance.activeBase n))
    {β : ℤ} (capβ : (safeSetCap n : ℤ) ≤ β)
    (excessFloor : ∀ Q, Witness G Q → β ≤ exc Q)
    {P : Finset (Fin n)} {j p a} (w : LeastSlackWalk G j P p a)
    (bad : ¬ GraphColourable (restrict (markedGraph G) P)) :
    ∃ k S u v b, LeastSlackWalk G (j + (k + 1)) S u v ∧
      GraphColourable (restrict (markedGraph G) S) ∧
      GeneralAllowance.activeBase n + k ≤ (liveSet G P).card ∧
      β + 8 * (k : ℤ) ≤ b ∧ b ≤ energy G P ∧ b ≤ liveDebt G P ∧
      p + (4 * (safeSetCap n : ℤ) - 16) * ((k : ℤ) + 1) -
        2 * (b - (β + 8 * (k : ℤ))) -
        2 * GeneralAllowance.allowance n k (liveDebt G P - b) ≤ u := by
  have price := localDegreePrice_of_cap_floor h4 cap
    (fun Q w => capβ.trans (excessFloor Q w))
  have pos : 0 < GeneralAllowance.activeBase n := by unfold GeneralAllowance.activeBase; omega
  have eq (k : ℕ) (g : ℤ) : GeneralAllowance.allowanceAt (safeSetCap n)
      (GeneralAllowance.activeBase n) k g = GeneralAllowance.allowance n k g :=
    GeneralAllowance.allowanceAt_activeBase n k g
  simpa only [eq] using
    leastSlack_paid_suffix_at_floor h4 cap cap8 pos orderFloor price excessFloor w bad

/-- The suffix bound at the root uses the same active debt as the contact
price layer. The resulting payment is for an actual terminal walk. -/
theorem leastSlack_paid_walk
    (h4 : G.CliqueFree 4) (cap : graphCap G (safeSetCap n))
    (hn : 14 ≤ n) (cap8 : 8 ≤ safeSetCap n)
    (orderFloor : OrderFloor G (GeneralAllowance.activeBase n))
    {β : ℤ} (capβ : (safeSetCap n : ℤ) ≤ β)
    (excessFloor : ∀ Q, Witness G Q → β ≤ exc Q)
    (bad : ¬ Erdos151.General.Colourable G) :
    ∃ k S p a b, LeastSlackWalk G (k+1) S p a ∧
      GraphColourable (restrict (markedGraph G) S) ∧
      GeneralAllowance.activeBase n + k ≤ supportSize G ∧
      β + 8 * (k : ℤ) ≤ b ∧ b ≤ exc (J G) ∧ b ≤ graphDebt G (active G) ∧
      (4 * (safeSetCap n : ℤ) - 16) * ((k : ℤ) + 1) -
        2 * (b - (β + 8 * (k : ℤ))) -
        2 * GeneralAllowance.allowance n k (graphDebt G (active G) - b) ≤ p := by
  have price := localDegreePrice_of_cap_floor h4 cap
    (fun Q w => capβ.trans (excessFloor Q w))
  have pos : 0 < GeneralAllowance.activeBase n := by unfold GeneralAllowance.activeBase; omega
  have eq (k : ℕ) (g : ℤ) : GeneralAllowance.allowanceAt (safeSetCap n)
      (GeneralAllowance.activeBase n) k g = GeneralAllowance.allowance n k g :=
    GeneralAllowance.allowanceAt_activeBase n k g
  simpa only [eq] using
    leastSlack_paid_walk_at_floor h4 cap cap8 pos orderFloor price excessFloor bad

theorem reduced_terminal_walk {r : Fin n → ℕ} {L : Links G r} (ret : Retained L)
    (stop : NoSigning G) (h4 : G.CliqueFree 4) (floor : WitnessExcessFloor G) :
    ∃ j P p a c, ∃ good : GoodColouring (restrict (markedGraph G) P) c,
      Walk G j P p a ∧ 8 * (j : ℤ) ≤ exc (J G) ∧ energy G P = 0 ∧
      GeneralAllowance.TerminalWidth (widthScore G r)
        (GeneralAllowance.graphEdgeCount (side (untrimmed good) false))
        (GeneralAllowance.graphEdgeCount (side (untrimmed good) true)) p := by
  obtain ⟨j,P,p,a,w,c,good⟩ := stop_exists (Walk.root (G := G))
  exact ⟨j,P,p,a,c,good,w,depth_bound h4 floor w,terminal_energy_zero ⟨c,good⟩,
    reduced_terminal_width ret stop good w⟩

variable {r : Fin n → ℕ}

/-- The initial walk residual is the width of the ambient edge partition. -/
theorem residual_root_eq_graphWidth : residual G Finset.univ = graphWidth G := by
  unfold residual graphWidth
  rw [mass_univ, mass_univ]
  unfold twice
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have part := degree_partition G x
  change 2 * (graphDegree (bare G) x : ℤ) + (graphDegree (markedGraph G) x : ℤ) =
    (graphDegree G x : ℤ) + (graphDegree (bare G) x : ℤ)
  omega

/-- The actual terminal comparison mass, payment and crossing credit
partition the host width. No retained-link price enters the identity. -/
theorem raw_terminal_width {j p a c} (w : Walk G j P p a)
    (good : GoodColouring (restrict (markedGraph G) P) c) :
    graphWidth G = 2*(GeneralAllowance.graphEdgeCount (side (untrimmed good) false)+
      GeneralAllowance.graphEdgeCount (side (untrimmed good) true))+p+2*a := by
  have massEq := side_mass (untrimmed good)
  rw [supported_mass (F := side (untrimmed good) false) (fun {_ _} e => e.2),
    supported_mass (F := side (untrimmed good) true) (fun {_ _} e => e.2)] at massEq
  have balance := (accounting w).2.2.2
  rw [residual_root_eq_graphWidth] at balance
  unfold residual at balance
  omega

/-- The reduced score is exactly three times the width priced by the
contact layer. Both sides use the original host degrees. -/
theorem reduced_widthScore_eq {L : Links G r} (ret : Retained L) (stop : NoSigning G) :
    widthScore G r = 3 * graphWidth G := by
  have h := saving_zero stop ret.retains
  unfold saving at h
  rw [residual_root_eq_graphWidth] at h
  omega

/-- Invoke separate comparison and numerical certificates on the terminal
order reached by the least-slack walk. The numerical certificate uses only
the established payment lower bound, never the unknown actual payment. -/
theorem leastSlack_endpoint_of_floors
    {L : Links G r} (ret : Retained L) (stop : NoSigning G)
    (h4 : G.CliqueFree 4) (cap : graphCap G (safeSetCap n))
    (cap8 : 8 ≤ safeSetCap n) {q : ℕ} (qPos : 0 < q)
    (orderFloor : OrderFloor G q) (degreePrice : LocalDegreePrice G)
    {β : ℤ} (excessFloor : ∀ Q, Witness G Q → β ≤ exc Q)
    (bad : ¬ Erdos151.General.Colourable G) {U : ℤ}
    (price : GeneralAllowance.EndpointPrice (widthScore G r) U)
    (floor : ℕ → ℕ)
    (comparison : ∀ k, k+1 ≤ n → q+k ≤ supportSize G →
      β + 8 * (k : ℤ) ≤ exc (J G) →
      GeneralAllowance.ComparisonEdgeFloor (N := n) (safeSetCap n)
        (n - (k+1)) (floor (n - (k+1))))
    (budget : ∀ k b, k+1 ≤ n → q+k ≤ supportSize G →
      β + 8 * (k : ℤ) ≤ b → b ≤ exc (J G) → b ≤ graphDebt G (active G) →
      U < 3 * (4 * (floor (n - (k+1)) : ℤ) +
        ((4 * (safeSetCap n : ℤ) - 16) * ((k : ℤ) + 1) -
          2 * (b - (β + 8 * (k : ℤ))) -
          2 * GeneralAllowance.allowanceAt (safeSetCap n) q k (graphDebt G (active G) - b)))) :
    False := by
  obtain ⟨k,P,p,a,b,w,⟨c,good⟩,order,lo,hi,debt,paid⟩ :=
    leastSlack_paid_walk_at_floor h4 cap cap8 qPos orderFloor degreePrice excessFloor bad
  have card := (accounting w.walk).1
  have depth : k+1 ≤ n := by omega
  have size : P.card = n - (k+1) := by omega
  have floorCert := comparison k depth order (lo.trans hi)
  let t := comparisons (untrimmed good) cap
  have edges := t.edge_floor (by rwa [size])
  have strict := budget k b depth order lo hi debt
  have width := reduced_terminal_width ret stop good w.walk
  apply GeneralAllowance.same_walk_contradiction width price
  unfold GeneralAllowance.RequiredPayment
  change 2 * (floor (n - (k+1)) : ℤ) ≤
    GeneralAllowance.graphEdgeCount (side (untrimmed good) false) +
      GeneralAllowance.graphEdgeCount (side (untrimmed good) true) at edges
  omega

end PaidDeletion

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

/-- The graph-linked endpoint upper bound already available from the
width-contact inequality, with the original host's active set. -/
noncomputable def widthContactUpper {n : ℕ} (G : SimpleGraph (Fin n)) : ℤ :=
  3 * (widthBase n + graphMarkedExcess G (active G) +
    2 * (∑ v : Fin n, graphPureExcess G (active G) v) - 2 * graphDebt G (active G))

theorem reduced_endpoint_price_widthContact {n : ℕ} {G : SimpleGraph (Fin n)}
    {r : Fin n → ℕ} {L : Links G r} (hn : 67 ≤ n) (h4 : G.CliqueFree 4)
    (stop : NoSigning G) (ret : Retained L) :
    GeneralAllowance.EndpointPrice (PaidDeletion.widthScore G r) (widthContactUpper G) := by
  have width := graph_width_contact_inequality G hn h4 (active G)
  unfold GeneralAllowance.EndpointPrice widthContactUpper
  rw [PaidDeletion.reduced_widthScore_eq ret stop]
  omega

/-- The gap in the raw width price is exactly the inactive-vertex slack.
A proved lower bound on this slack can be subtracted from the price. -/
theorem reduced_widthContact_identity {n : Nat} {G : SimpleGraph (Fin n)}
    {r : Fin n -> Nat} {L : Links G r} (stop : NoSigning G) (ret : Retained L) :
    PaidDeletion.widthScore G r = widthContactUpper G - 3 * graphWidthSlack G (active G) := by
  have h := graph_width_contact_identity G (active G)
  rw [PaidDeletion.reduced_widthScore_eq ret stop]
  unfold widthContactUpper
  omega

theorem reduced_endpoint_price_of_widthSlack {n : ℕ} {G : SimpleGraph (Fin n)}
    {r : Fin n → ℕ} {L : Links G r} (stop : NoSigning G) (ret : Retained L)
    {lower : ℤ} (bound : lower ≤ graphWidthSlack G (active G)) :
    GeneralAllowance.EndpointPrice (PaidDeletion.widthScore G r) (widthContactUpper G - 3 * lower) := by
  unfold GeneralAllowance.EndpointPrice
  rw [reduced_widthContact_identity stop ret]
  omega

/-- The inactive slack covers every marked edge crossing the active set.
The resulting upper price uses induced excess, with no crossing surcharge. -/
theorem reduced_endpoint_price_induced {n : ℕ} {G : SimpleGraph (Fin n)}
    {r : Fin n → ℕ} {L : Links G r} (stop : NoSigning G) (ret : Retained L) :
    GeneralAllowance.EndpointPrice (PaidDeletion.widthScore G r)
      (3 * (widthBase n + graphInducedExcess G (active G) +
        2 * (∑ v : Fin n, graphPureExcess G (active G) v) - 2 * graphDebt G (active G))) := by
  have price := reduced_endpoint_price_of_widthSlack stop ret
    (graphCrossingMarks_le_widthSlack G (active G))
  unfold GeneralAllowance.EndpointPrice widthContactUpper at price
  rw [graphMarkedExcess_eq_induced_add_crossing] at price
  unfold GeneralAllowance.EndpointPrice
  omega

/-- Convert a separately proved affine endpoint-price certificate into an
upper bound on the reduced host width. The contact inequality is proved
from the same retained links and contact sources. -/
theorem reduced_endpoint_price_of_contact {n : ℕ} {G : SimpleGraph (Fin n)}
    {r : Fin n → ℕ} {L : Links G r} (hn : 67 ≤ n) (h4 : G.CliqueFree 4)
    (done : Complete G) (stop : NoSigning G) (ret : Retained L) (src : ContactSources n G r)
    {U rate : ℤ} (nonneg : 0 ≤ rate)
    (certificate : 3 * graphWidth G - U ≤ rate *
      ((contactCoeffX n : ℤ) * (∑ v : Fin n, graphPureExcess G (active G) v) +
        (contactCoeffD n : ℤ) * graphDebt G (active G) - (contactRhs n : ℤ))) :
    GeneralAllowance.EndpointPrice (PaidDeletion.widthScore G r) U := by
  have contact := contact_inputs_inequality hn h4 done ret src
  change _ + (contactCoeffD n : ℤ) * graphDebt G (active G) ≤ _ at contact
  rw [PaidDeletion.reduced_widthScore_eq ret stop]
  exact GeneralAllowance.endpointPrice_of_affine nonneg contact certificate

/-- The induced marked excess priced at the endpoint is precisely the
initial live excess used by the least-slack payment theorem. -/
theorem graphInducedExcess_active_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    graphInducedExcess G (active G) = exc (J G) := by
  unfold graphInducedExcess
  rw [exc_eq_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp only [support_J_iff_active v]
  by_cases h : active G v
  · have deg : graphDegree (J G) v = graphInducedMarkedDegree G (active G) v := by
      unfold graphDegree graphInducedMarkedDegree gcount graphSupport
      apply congrArg Finset.card
      apply Finset.ext
      intro y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change ((markedGraph G).Adj v y ∧ active G v ∧ active G y) ↔
        (markedGraph G).Adj v y ∧ active G y
      simp only [h, true_and]
    simp [h, deg]
  · have zero : graphDegree (J G) v = 0 := by
      unfold graphDegree
      simp [J, h]
    simp [h, zero]

/-- The cap keeps every live slack nonnegative, so induced excess is no
larger than the active debt. -/
theorem PaidDeletion.initial_energy_le_debt {n : ℕ} {G : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) (cap : graphCap G (safeSetCap n)) :
    exc (J G) ≤ graphDebt G (active G) := by
  have h : 0 ≤ ∑ v ∈ liveSet G Finset.univ, slackAt G Finset.univ v :=
    Finset.sum_nonneg fun v _ => slack_nonneg h4 cap v
  rw [slack_sum, energy_root, liveDebt_root] at h
  omega

/-- At the root, every ambient crossing mark uses one unit of the
difference between active debt and induced energy. -/
theorem PaidDeletion.crossing_marks_le_initial_gap {n : ℕ}
    {G : SimpleGraph (Fin n)} (h4 : G.CliqueFree 4)
    (cap : graphCap G (safeSetCap n)) :
    graphCrossingMarks G (active G) ≤ graphDebt G (active G) - exc (J G) := by
  rw [← PaidDeletion.liveDebt_root, ← PaidDeletion.energy_root, ← PaidDeletion.slack_sum]
  have root : liveSet G Finset.univ = graphSupport (active G) := by
    ext x
    simp [graphSupport, PaidDeletion.liveSet_univ]
  rw [root, graphSupport, Finset.sum_filter]
  unfold graphCrossingMarks
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : active G x
  · simp only [hx, if_true]
    have deg := degree_partition G x
    have bound := graphDegree_le_of_cap h4 cap x
    have marked := graphMarkedDegree_eq_induced_add_crossing G (active G) x
    unfold PaidDeletion.slackAt
    rw [root, PaidDeletion.into_card, PaidDeletion.into_card]
    have induced : ((graphSupport (active G)).filter ((Erdos151.General.markedGraph G).Adj x)).card =
        graphInducedMarkedDegree G (active G) x := by
      unfold graphInducedMarkedDegree gcount graphSupport
      congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_comm
    rw [induced]
    change (graphCrossingMarkedAt G (active G) x : Int) ≤
      (safeSetCap n : Int) - (graphDegree (PaidDeletion.bare G) x : Int) -
        (graphInducedMarkedDegree G (active G) x : Int)
    change (graphDegree (Erdos151.General.markedGraph G) x : Nat) = _ at marked
    omega
  · simp [hx]

namespace PaidDeletion

noncomputable def inactiveVertices {n : Nat} (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  graphSupport (fun v => ¬ active G v)

theorem inactiveVertices_card {n : Nat} (G : SimpleGraph (Fin n)) :
    supportSize G + (inactiveVertices G).card = n := by
  classical
  have sum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := active G)
  have complement : (Finset.univ.filter fun v => ¬ active G v) = inactiveVertices G := by
    ext v
    simp [inactiveVertices, graphSupport]
  rw [complement] at sum
  simpa [supportSize, gcount, graphSupport] using sum

/-- Inactive vertices survive, and each bare incidence they lose is
charged to the bare part of the paid deletion. -/
theorem Walk.inactive_bare_budget {n j : ℕ} {G : SimpleGraph (Fin n)}
    {P : Finset (Fin n)} {p a} (w : Walk G j P p a) (h4 : G.CliqueFree 4) :
    inactiveVertices G ⊆ P ∧
      16*(j : Int) + 4*((∑ v ∈ inactiveVertices G, (graphBareDegree G v : Int)) -
        (∑ v ∈ inactiveVertices G, into (bare G) P v)) ≤ p := by
  let I := inactiveVertices G
  induction w with
  | root =>
      refine ⟨Finset.subset_univ _, ?_⟩
      have eq (v : Fin n) : into (bare G) Finset.univ v = (graphBareDegree G v : Int) := by
        rw [into_card]
        rfl
      simp [eq]
  | @step j P p a x _ hx ih =>
      have act : active G x := by
        obtain ⟨Q, wQ, _, hit⟩ := hx
        exact ⟨Q, wQ, hit⟩
      have off : x ∉ I := by
        simpa only [I, inactiveVertices, graphSupport, Finset.mem_filter, Finset.mem_univ,
          true_and, not_not] using act
      have sub : I ⊆ P.erase x := by
        intro v hv
        exact Finset.mem_erase.mpr ⟨fun eq => off (eq ▸ hv), ih.1 hv⟩
      have rows (v : Fin n) : into (bare G) P v = into (bare G) (P.erase x) v +
          incidence (bare G) x v := by
        unfold into
        have sym : incidence (bare G) v x = incidence (bare G) x v := by
          simp only [incidence, (bare G).adj_comm v x]
        rw [← sym]
        exact (Finset.sum_erase_add P _ hx.mem).symm
      have loss : (∑ v ∈ I, into (bare G) P v) =
          (∑ v ∈ I, into (bare G) (P.erase x) v) + into (bare G) I x := by
        unfold into at *
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => rows v
      have charge := into_mono (bare G) ih.1 x
      have degree := live_degree h4 hx
      have live : 8 ≤ into (markedGraph G) (liveSet G P) x := by
        rw [into_card]
        exact_mod_cast degree
      refine ⟨sub, ?_⟩
      have prev := ih.2
      change _ + 4*((∑ v ∈ I, (graphBareDegree G v : Int)) -
        (∑ v ∈ I, into (bare G) P v)) ≤ _ at prev
      change 16*((j+1 : Nat) : Int) + 4*((∑ v ∈ I, (graphBareDegree G v : Int)) -
        (∑ v ∈ I, into (bare G) (P.erase x) v)) ≤ p + payAt G P x
      unfold payAt
      dsimp only [I] at prev loss ⊢
      omega

/-- Bare incidences lost from the original inactive vertices. -/
noncomputable def inactiveBareLoss {n : Nat} (G : SimpleGraph (Fin n))
    (P : Finset (Fin n)) : Int :=
  (∑ v ∈ inactiveVertices G, (graphBareDegree G v : Int)) -
    ∑ v ∈ inactiveVertices G, into (bare G) P v

private theorem bare_into_erase {n : Nat} {G : SimpleGraph (Fin n)}
    {P : Finset (Fin n)} {x : Fin n} (hx : x ∈ P) (v : Fin n) :
    into (bare G) P v = into (bare G) (P.erase x) v + incidence (bare G) x v := by
  have sym : incidence (bare G) v x = incidence (bare G) x v := by
    simp only [incidence, (bare G).adj_comm v x]
  rw [← sym]
  exact (Finset.sum_erase_add P _ hx).symm

theorem inactiveBareLoss_erase {n : Nat} {G : SimpleGraph (Fin n)}
    {P : Finset (Fin n)} {x : Fin n} (hx : x ∈ P) :
    inactiveBareLoss G (P.erase x) =
      inactiveBareLoss G P + into (bare G) (inactiveVertices G) x := by
  have row : (∑ v ∈ inactiveVertices G, into (bare G) P v) =
      (∑ v ∈ inactiveVertices G, into (bare G) (P.erase x) v) +
        (∑ v ∈ inactiveVertices G, incidence (bare G) x v) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => bare_into_erase (G := G) hx v
  unfold inactiveBareLoss
  change _ = _ + ∑ v ∈ inactiveVertices G, incidence (bare G) x v
  rw [row]
  ring

/-- Original inactive contacts cannot contribute to the surviving
live debt. This estimate also charges vertices lost in addition to x
by their nonnegative pre-deletion debts. -/
theorem Walk.liveDebt_erase_inactive {n j : Nat} {G : SimpleGraph (Fin n)}
    {P : Finset (Fin n)} {p a x} (w : Walk G j P p a) (h4 : G.CliqueFree 4)
    (cap : graphCap G (safeSetCap n)) (hx : Live G P x) :
    liveDebt G (P.erase x) ≤ liveDebt G P + ((safeSetCap n : Int)-8) -
      2*(slackAt G P x+extraAt G P x) - into (bare G) (inactiveVertices G) x := by
  classical
  let U := liveSet G P
  let S := liveSet G (P.erase x)
  let I := inactiveVertices G
  let d (v : Fin n) := (safeSetCap n : Int)-8-into (bare G) P v
  have liveX : x ∈ U := Finset.mem_filter.mpr ⟨hx.mem,hx⟩
  have sub : S ⊆ U.erase x := by
    intro v hv
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).1,
      liveSet_subset (Finset.erase_subset x P) hv⟩
  have old_nonneg (v : Fin n) (hv : v ∈ U.erase x) : 0 ≤ d v := by
    have s := slack_nonneg (P := P) h4 cap v
    have e := live_weight_nonneg h4 (Finset.mem_of_mem_erase hv)
    change 0 ≤ extraAt G P v at e
    unfold slackAt extraAt at *
    dsimp [d]
    omega
  have dsum : (∑ v ∈ S, d v) ≤ ∑ v ∈ U.erase x, d v :=
    Finset.sum_le_sum_of_subset_of_nonneg sub fun v hv _ => old_nonneg v hv
  have dis : Disjoint S I := by
    apply Finset.disjoint_left.mpr
    intro v hv hi
    have act : active G v := by
      obtain ⟨Q,wQ,_,hit⟩ := (Finset.mem_filter.mp hv).2
      exact ⟨Q,wQ,hit⟩
    exact (show ¬ active G v by simpa [I, inactiveVertices, graphSupport] using hi) act
  have inP : S ∪ I ⊆ P :=
    Finset.union_subset (fun v hv => Finset.mem_of_mem_erase (Finset.mem_filter.mp hv).1)
      (w.inactive_bare_budget h4).1
  have inc : into (bare G) S x + into (bare G) I x ≤ into (bare G) P x := by
    have bound := into_mono (bare G) inP x
    unfold into at *
    rw [Finset.sum_union dis] at bound
    exact bound
  have row (v : Fin n) :
      (safeSetCap n : Int)-8-into (bare G) (P.erase x) v =
        d v + incidence (bare G) x v := by
    have split := bare_into_erase (G := G) hx.mem v
    dsimp [d]
    omega
  have debtSplit := Finset.sum_erase_add U d liveX
  change _ + d x = (∑ v ∈ U, d v) at debtSplit
  change (∑ v ∈ S, ((safeSetCap n : Int)-8-into (bare G) (P.erase x) v)) ≤
    (∑ v ∈ U, d v) + ((safeSetCap n : Int)-8) -
      2*(slackAt G P x+extraAt G P x) - into (bare G) I x
  simp only [row, Finset.sum_add_distrib]
  change _ + into (bare G) S x ≤ _
  dsimp [d] at debtSplit dsum ⊢
  unfold slackAt extraAt
  omega

private theorem Walk.saturated_partition {n j : Nat} {G : SimpleGraph (Fin n)}
    {P : Finset (Fin n)} {p a} (w : Walk G j P p a) (h4 : G.CliqueFree 4)
    (sat : (liveSet G P).card+j = (liveSet G Finset.univ).card) :
    Disjoint (liveSet G P) (inactiveVertices G) ∧
      liveSet G P ∪ inactiveVertices G = P := by
  classical
  have dis : Disjoint (liveSet G P) (inactiveVertices G) := by
    apply Finset.disjoint_left.mpr
    intro v hv hi
    have act : active G v := by
      obtain ⟨Q,wQ,_,hit⟩ := (Finset.mem_filter.mp hv).2
      exact ⟨Q,wQ,hit⟩
    have off : ¬ active G v := by
      simpa [inactiveVertices, graphSupport] using hi
    exact off act
  have cardRoot : (liveSet G Finset.univ).card = supportSize G := by
    unfold supportSize gcount graphSupport
    congr 1 <;> ext v <;> simp [liveSet_univ]
  have hcard := (accounting w).1
  have inactive := inactiveVertices_card G
  refine ⟨dis, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · exact Finset.union_subset (Finset.filter_subset _ _) (w.inactive_bare_budget h4).1
  · rw [Finset.card_union_of_disjoint dis]
    omega

/-- Inactive bare contacts reduce the next debt gap by exactly their
incidence count on every nonterminal step of a saturated prefix. -/
theorem Walk.saturated_gap_erase {n j : Nat} {G : SimpleGraph (Fin n)}
    {P : Finset (Fin n)} {p a x} (w : Walk G j P p a) (h4 : G.CliqueFree 4)
    (hx : Live G P x)
    (sat : (liveSet G P).card+j = (liveSet G Finset.univ).card)
    (card : (liveSet G (P.erase x)).card+1 = (liveSet G P).card) :
    liveDebt G (P.erase x)-energy G (P.erase x) =
      liveDebt G P-energy G P + (safeSetCap n : Int) -
        2*slackAt G P x - into (bare G) (inactiveVertices G) x := by
  classical
  let U := liveSet G P
  let N := inactiveVertices G
  let d (v : Fin n) := (safeSetCap n : Int)-8-into (bare G) P v
  obtain ⟨dis, partition⟩ := w.saturated_partition h4 sat
  have xmem : x ∈ U := Finset.mem_filter.mpr ⟨hx.mem,hx⟩
  have split : into (bare G) P x =
      into (bare G) U x + into (bare G) N x := by
    change U ∪ N = P at partition
    change Disjoint U N at dis
    unfold into
    rw [← partition, Finset.sum_union dis]
  have row (v : Fin n) :
      (safeSetCap n : Int)-8-into (bare G) (P.erase x) v =
      d v + incidence (bare G) x v := by
    have h := bare_into_erase (G := G) hx.mem v
    dsimp [d]
    omega
  have debt : liveDebt G (P.erase x) =
      liveDebt G P - d x + into (bare G) U x := by
    unfold liveDebt
    rw [liveSet_erase_of_card_eq hx card]
    change (∑ v ∈ U.erase x, ((safeSetCap n : Int)-8-into (bare G) (P.erase x) v)) =
      (∑ v ∈ U, d v) - d x + into (bare G) U x
    simp_rw [row]
    rw [Finset.sum_add_distrib]
    have rem := Finset.sum_erase_add U d xmem
    have inc := Finset.sum_erase_add U (incidence (bare G) x) xmem
    have zero : incidence (bare G) x x = 0 := by simp [incidence]
    rw [zero, add_zero] at inc
    change _ = into (bare G) U x at inc
    omega
  have drop := energy_erase_singleton hx card
  unfold slackAt extraAt at *
  dsimp only [U,N,d] at *
  omega

private theorem leastSlack_at_most {n : Nat} {G : SimpleGraph (Fin n)}
    {P : Finset (Fin n)} {x : Fin n} {q : Nat} (h4 : G.CliqueFree 4)
    (cap : graphCap G (safeSetCap n)) (qPos : 0 < q) (room : q ≤ (liveSet G P).card)
    (least : ∀ y ∈ liveSet G P, slackAt G P x ≤ slackAt G P y) :
    slackAt G P x ≤ (liveDebt G P-energy G P)/(q : Int) := by
  have sum : (∑ _ ∈ liveSet G P, slackAt G P x) ≤
      ∑ y ∈ liveSet G P, slackAt G P y := Finset.sum_le_sum fun y hy => least y hy
  have avg : ((liveSet G P).card : Int) * slackAt G P x ≤ liveDebt G P-energy G P := by
    simpa [slack_sum, nsmul_eq_mul] using sum
  apply (Int.le_ediv_iff_mul_le (by omega)).mpr
  rw [Int.mul_comm]
  exact (Int.mul_le_mul_of_nonneg_right (by omega) (slack_nonneg h4 cap x)).trans avg

/-- A potential checked against the allowed slack and inactive-contact
transitions bounds the coupled payment on a saturated prefix. -/
theorem LeastSlackWalk.coupled_prefix {n j q K : Nat} {G : SimpleGraph (Fin n)}
    {P : Finset (Fin n)} {p a} (w : LeastSlackWalk G j P p a)
    (h4 : G.CliqueFree 4) (cap : graphCap G (safeSetCap n)) (cap14 : safeSetCap n = 14)
    (qPos : 0 < q) (limit : Int) (R : Nat → Int → Int)
    (transition : ∀ k g s b, k < K → 0 ≤ g → g ≤ limit+14*((K-(k+1) : Nat) : Int) →
      0 ≤ s → s ≤ g/((q+(k+1) : Nat) : Int) → 0 ≤ b → s+b ≤ 6 →
      R (k+1) g ≤ 440-44*s-6*b+R k (g+14-2*s-b))
    (initial : graphDebt G (active G)-exc (J G) ≤ limit)
    (sat : (liveSet G P).card+j = (liveSet G Finset.univ).card)
    {k : Nat} (depth : j+k = K) (room : q+k ≤ (liveSet G P).card) :
    liveDebt G P-energy G P ≤ limit+14*(j : Int) ∧
    R K (graphDebt G (active G)-exc (J G)) ≤
      11*p-6*inactiveBareLoss G P+11*(exc (J G)-energy G P-8*(j : Int))+
        R k (liveDebt G P-energy G P) := by
  induction w generalizing k with
  | root =>
      have loss : inactiveBareLoss G Finset.univ = 0 := by
        have eq (v : Fin n) : into (bare G) Finset.univ v = (graphBareDegree G v : Int) := by
          rw [into_card]
          rfl
        simp [inactiveBareLoss, eq]
      simp [energy_root, liveDebt_root, loss, show k=K by omega, initial]
  | @step j P p a x prev hx least ih =>
      have shrink := liveSet_card_step hx
      have before := prev.walk.live_depth_bound
      have hs : (liveSet G P).card+j = (liveSet G Finset.univ).card := by omega
      have card : (liveSet G (P.erase x)).card+1 = (liveSet G P).card := by omega
      obtain ⟨oldGap, oldPay⟩ := ih hs (k := k+1) (by omega) (by omega)
      let g := liveDebt G P-energy G P
      let s := slackAt G P x
      let b := into (bare G) (inactiveVertices G) x
      have s0 : 0 ≤ s := slack_nonneg h4 cap x
      have b0 : 0 ≤ b := into_nonneg _ _ _
      have e0 : 0 ≤ extraAt G P x := live_weight_nonneg h4 (Finset.mem_filter.mpr ⟨hx.mem,hx⟩)
      have picked : s ≤ g/((q+(k+1) : Nat) : Int) :=
        leastSlack_at_most h4 cap (by omega) (by omega) least
      have g0 : 0 ≤ g := by
        have h := (Int.le_ediv_iff_mul_le (by omega : 0 < ((q+(k+1) : Nat) : Int))).mp (s0.trans picked)
        omega
      have bP : b ≤ into (bare G) P x :=
        into_mono _ (prev.walk.inactive_bare_budget h4).1 _
      have sumb : s+b ≤ 6 := by
        dsimp [s]
        unfold slackAt extraAt at *
        rw [cap14]
        omega
      have gap := prev.walk.saturated_gap_erase h4 hx hs card
      rw [cap14] at gap
      change liveDebt G (P.erase x)-energy G (P.erase x) = g+14-2*s-b at gap
      have leG : g ≤ limit+14*((K-(k+1) : Nat) : Int) := by
        rw [show K-(k+1)=j by omega]
        exact oldGap
      have price := transition k g s b (by omega) g0 leG s0 picked b0 sumb
      have drop := energy_erase_singleton hx card
      have loss := inactiveBareLoss_erase (G := G) hx.mem
      have pay := payAt_eq_slack (G := G) (P := P) x
      rw [cap14] at pay
      change payAt G P x = 40-4*s-2*extraAt G P x at pay
      change inactiveBareLoss G (P.erase x) = inactiveBareLoss G P+b at loss
      refine ⟨by omega, ?_⟩
      rw [gap]
      change R K (graphDebt G (active G)-exc (J G)) ≤ _ at oldPay
      change R (k+1) g ≤ _ at price
      change R K (graphDebt G (active G)-exc (J G)) ≤
        11*(p+payAt G P x)-6*inactiveBareLoss G (P.erase x)+
          11*(exc (J G)-energy G (P.erase x)-8*((j+1 : Nat) : Int))+
          R k (g+14-2*s-b)
      change R K (graphDebt G (active G)-exc (J G)) ≤
        11*p-6*inactiveBareLoss G P+11*(exc (J G)-energy G P-8*(j : Int))+R (k+1) g at oldPay
      omega

/-- Include the final deletion, where the retained energy need not
drop by the singleton formula. The minimum-slack bound controls the
remaining contribution without making a singleton assumption there. -/
theorem LeastSlackWalk.coupled_payment {n K q : Nat} {G : SimpleGraph (Fin n)}
    {P : Finset (Fin n)} {p a x} (w : LeastSlackWalk G K P p a)
    (h4 : G.CliqueFree 4) (cap : graphCap G (safeSetCap n)) (cap14 : safeSetCap n = 14)
    (qPos : 0 < q) (limit : Int) (R : Nat → Int → Int)
    (transition : ∀ k g s b, k < K → 0 ≤ g → g ≤ limit+14*((K-(k+1) : Nat) : Int) →
      0 ≤ s → s ≤ g/((q+(k+1) : Nat) : Int) → 0 ≤ b → s+b ≤ 6 →
      R (k+1) g ≤ 440-44*s-6*b+R k (g+14-2*s-b))
    (base : ∀ g, 0 ≤ g → g ≤ limit+14*(K : Int) →
      R 0 g ≤ 308-22*min 6 (g/(q : Int)))
    (initial : graphDebt G (active G)-exc (J G) ≤ limit)
    (sat : (liveSet G P).card+K = (liveSet G Finset.univ).card)
    (room : q ≤ (liveSet G P).card) (hx : Live G P x)
    (least : ∀ y ∈ liveSet G P, slackAt G P x ≤ slackAt G P y) :
    R K (graphDebt G (active G)-exc (J G)) ≤
      11*(p+payAt G P x)-6*inactiveBareLoss G (P.erase x)+
        11*(exc (J G)-energy G P-8*(K : Int)) := by
  obtain ⟨bound, prefixPay⟩ := w.coupled_prefix h4 cap cap14 qPos limit R transition
    initial sat (k := 0) (by omega) (by omega)
  let g := liveDebt G P-energy G P
  let s := slackAt G P x
  let b := into (bare G) (inactiveVertices G) x
  have s0 : 0 ≤ s := slack_nonneg h4 cap x
  have picked : s ≤ g/(q : Int) := leastSlack_at_most h4 cap qPos room least
  have nonneg : 0 ≤ g := by
    have h := (Int.le_ediv_iff_mul_le (by omega : 0 < (q : Int))).mp (s0.trans picked)
    omega
  have b0 : 0 ≤ b := into_nonneg _ _ _
  have e0 : 0 ≤ extraAt G P x := live_weight_nonneg h4 (Finset.mem_filter.mpr ⟨hx.mem,hx⟩)
  have bP : b ≤ into (bare G) P x := into_mono _ (w.walk.inactive_bare_budget h4).1 _
  have sum : s+extraAt G P x+b ≤ 6 := by
    dsimp [s]
    unfold slackAt extraAt
    rw [cap14]
    omega
  have choice : s ≤ min 6 (g/(q : Int)) := le_min (by omega) picked
  have last := base g nonneg bound
  have pay := payAt_eq_slack (G := G) (P := P) x
  rw [cap14] at pay
  change payAt G P x = 40-4*s-2*extraAt G P x at pay
  have loss := inactiveBareLoss_erase (G := G) hx.mem
  change inactiveBareLoss G (P.erase x) = inactiveBareLoss G P+b at loss
  change _ ≤ 11*p-6*inactiveBareLoss G P+
    11*(exc (J G)-energy G P-8*(K : Int))+ R 0 g at prefixPay
  omega

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- Positive live energy rules out six units of slack at a
least-slack vertex when the host cap is fourteen. -/
theorem least_slack_le_five (cap14 : safeSetCap n = 14)
    {P : Finset (Fin n)} {x : Fin n} (positive : 0 < energy G P)
    (least : ∀ y ∈ liveSet G P, slackAt G P x ≤ slackAt G P y) :
    slackAt G P x ≤ 5 := by
  by_contra! large
  have nonpositive : energy G P ≤ 0 := by
    rw [energy_sum]
    apply Finset.sum_nonpos
    intro y hy
    have hs := least y hy
    have bare0 := into_nonneg (bare G) P y
    unfold slackAt at hs large
    rw [cap14] at hs large
    omega
  omega

private theorem exists_least_slack_max_excess {P : Finset (Fin n)}
    (nonempty : (liveSet G P).Nonempty) :
    ∃ x ∈ liveSet G P,
      (∀ y ∈ liveSet G P, slackAt G P x ≤ slackAt G P y) ∧
      (∀ y ∈ liveSet G P, slackAt G P y = slackAt G P x →
        extraAt G P y ≤ extraAt G P x) := by
  obtain ⟨v,hv,minimal⟩ := Finset.exists_min_image _ (slackAt G P) nonempty
  let tied := (liveSet G P).filter (fun y => slackAt G P y = slackAt G P v)
  obtain ⟨x,hx,maximal⟩ := Finset.exists_max_image tied (extraAt G P)
    ⟨v,Finset.mem_filter.mpr ⟨hv,rfl⟩⟩
  obtain ⟨live,eq⟩ := Finset.mem_filter.mp hx
  exact ⟨x,live,fun y hy => eq ▸ minimal y hy,
    fun y hy same => maximal y (Finset.mem_filter.mpr ⟨hy,same.trans eq⟩)⟩

private theorem zero_slack_energy_bound {P : Finset (Fin n)} {x : Fin n} {N : Nat}
    (cap14 : safeSetCap n = 14) (h4 : G.CliqueFree 4) (cap : graphCap G (safeSetCap n))
    (zero : slackAt G P x = 0)
    (largest : ∀ y ∈ liveSet G P, slackAt G P y = slackAt G P x →
      extraAt G P y ≤ extraAt G P x)
    (count : (liveSet G P).card ≤ N)
    (e5 : extraAt G P x ≤ 5) (e0 : 0 ≤ extraAt G P x) :
    energy G P ≤ (N : Int)*extraAt G P x+
      (5-extraAt G P x)*(liveDebt G P-energy G P) := by
  let e := extraAt G P x
  have point (y : Fin n) (hy : y ∈ liveSet G P) :
      extraAt G P y ≤ e+(5-e)*slackAt G P y := by
    by_cases h : slackAt G P y = 0
    · simpa [h,e] using largest y hy (h.trans zero.symm)
    · have hs := slack_nonneg (P := P) h4 cap y
      have bare0 := into_nonneg (bare G) P y
      have ey : extraAt G P y ≤ 5 := by
        unfold slackAt at hs h
        unfold extraAt
        rw [cap14] at hs h
        omega
      have lower := Int.mul_le_mul_of_nonneg_left
        (show 1 ≤ slackAt G P y by omega) (show 0 ≤ 5-e by exact Int.sub_nonneg.mpr e5)
      rw [mul_one] at lower
      omega
  have sum := Finset.sum_le_sum point
  rw [Finset.sum_add_distrib, Finset.sum_const,nsmul_eq_mul, ← Finset.mul_sum,slack_sum] at sum
  change (∑ y ∈ liveSet G P, (into (markedGraph G) (liveSet G P) y-8)) ≤ _ at sum
  rw [← energy_sum] at sum
  have scale := Int.mul_le_mul_of_nonneg_right (show ((liveSet G P).card : Int) ≤ N by
    exact_mod_cast count) e0
  linarith only [sum,scale]


/-- The actual energy envelope at a maximum-excess least-slack choice. -/
theorem all_slack_energy_bound {P : Finset (Fin n)} {x : Fin n}
    (cap14 : safeSetCap n = 14) (h4 : G.CliqueFree 4) (cap : graphCap G (safeSetCap n))
    (least : ∀ y ∈ liveSet G P, slackAt G P x ≤ slackAt G P y)
    (largest : ∀ y ∈ liveSet G P, slackAt G P y = slackAt G P x →
      extraAt G P y ≤ extraAt G P x) :
    let h := ((liveSet G P).card : Int)
    let s := slackAt G P x
    let e := extraAt G P x
    energy G P ≤ h*e+max 0 (5-s-e)*min h (liveDebt G P-energy G P-h*s) := by
  dsimp only
  let h := ((liveSet G P).card : Int)
  let s := slackAt G P x
  let e := extraAt G P x
  let c := max 0 (5-s-e)
  have c0 : 0 ≤ c := le_max_left _ _
  have point (y : Fin n) (hy : y ∈ liveSet G P) :
      extraAt G P y ≤ e+c ∧ extraAt G P y ≤ e+c*(slackAt G P y-s) := by
    by_cases eq : slackAt G P y = s
    · have ey := largest y hy eq
      rw [eq,sub_self,mul_zero]
      exact ⟨by omega, by simpa [e] using ey⟩
    · have strict : s+1 ≤ slackAt G P y := by have := least y hy; omega
      have bare0 := into_nonneg (bare G) P y
      have yBound : extraAt G P y ≤ 5-s := by
        unfold slackAt at strict
        unfold extraAt
        rw [cap14] at strict
        omega
      have cLarge : 5-s-e ≤ c := le_max_right _ _
      have mul := Int.mul_le_mul_of_nonneg_left
        (show 1 ≤ slackAt G P y-s by omega) c0
      rw [mul_one] at mul
      omega
  have sumE : (∑ y ∈ liveSet G P, extraAt G P y) = energy G P := by
    rw [energy_sum]
    rfl
  have sum₁ := Finset.sum_le_sum fun y hy => (point y hy).1
  rw [sumE,Finset.sum_const,nsmul_eq_mul,mul_add] at sum₁
  have sum₂ := Finset.sum_le_sum fun y hy => (point y hy).2
  rw [sumE,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,
    Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,slack_sum] at sum₂
  change energy G P ≤ h*e+c*min h (liveDebt G P-energy G P-h*s)
  by_cases cmp : h ≤ liveDebt G P-energy G P-h*s
  · rw [min_eq_left cmp,mul_comm c h]
    exact sum₁
  · rw [min_eq_right (by omega)]
    exact sum₂

/-- The ordinary and coupled bounds hold on one terminal suffix.
The potential is quantified after the suffix, so its coefficients
and table can be selected using the actual deletion depth. -/
theorem leastSlack_priced_suffix
    (h4 : G.CliqueFree 4) (cap : graphCap G (safeSetCap n))
    (cap14 : safeSetCap n = 14) {qFloor : ℕ} (qPos : 0 < qFloor)
    (orderFloor : OrderFloor G qFloor)
    (degreePrice : LocalDegreePrice G) {β : ℤ}
    (excessFloor : ∀ Q, Witness G Q → β ≤ exc Q)
    {limit : Int} (selected : limit = 6 ∨ (limit = 5 ∧ 0 < β))
    {P : Finset (Fin n)} {j p a} (w : LeastSlackWalk G j P p a)
    (bad : ¬ GraphColourable (restrict (markedGraph G) P)) :
    ∃ k S u v b, LeastSlackWalk G (j + (k + 1)) S u v ∧
      GraphColourable (restrict (markedGraph G) S) ∧
      qFloor + k ≤ (liveSet G P).card ∧
      β + 8 * (k : ℤ) ≤ b ∧ b ≤ energy G P ∧ b ≤ liveDebt G P ∧
      p + (4 * (safeSetCap n : ℤ) - 16) * ((k : ℤ) + 1) -
        2 * (b - (β + 8 * (k : ℤ))) -
        2 * GeneralAllowance.allowanceAt (safeSetCap n) qFloor k (liveDebt G P - b) ≤ u ∧
      (∀ N : Nat, (liveSet G P).card ≤ N →
        Order85Feasibility.feasible qFloor β k (liveDebt G P-b).toNat
          (b-(β+8*(k : Int))).toNat N = true) ∧
      ∀ {weight lossWeight : Int} (rho : Int), 0 ≤ lossWeight → lossWeight ≤ weight →
      ∀ (maxDepth : Nat) (gapLimit : Nat → Int) (R : Nat → Int → Int) (capacity : Nat → Nat),
      (∀ i, i < maxDepth → capacity (i+1) ≤ capacity i+1) →
      (∀ i, i < maxDepth → gapLimit (i+1)+14 ≤ gapLimit i) →
      (∀ g s e c, 0 ≤ g → g ≤ gapLimit 0 → 0 ≤ s →
        s ≤ min limit (g/(qFloor : Int)) → 0 ≤ e → 0 ≤ c → s+e+c ≤ 6 →
        (40-4*s-2*e)%4 = (u-p+2*(b-(β+8*(k : Int))))%4 →
        R 0 g ≤ weight*(40-4*s-2*e)-lossWeight*c) →
      (∀ k g g' slack excess charge (h : Nat), k < maxDepth → 0 ≤ g → g ≤ gapLimit (k+1) →
        0 ≤ g' → g' ≤ g+14-2*slack-charge → 0 ≤ slack →
        slack ≤ g/((qFloor+1+k : Nat) : Int) → slack ≤ limit → 0 ≤ excess → excess ≤ charge → slack+charge ≤ 6 →
        qFloor+(k+1) ≤ h → h ≤ capacity (k+1) → (h : Int)*slack ≤ g →
        β+8*((k+1 : Nat) : Int) ≤
          (h : Int)*excess+max 0 (5-slack-excess)*min (h : Int) (g-(h : Int)*slack) →
        R (k+1) g ≤ weight*(40-4*slack)-lossWeight*charge+rho*excess+R k g') →
      k ≤ maxDepth → (liveSet G P).card ≤ capacity k → liveDebt G P-b ≤ gapLimit k →
      R k (liveDebt G P-b) ≤ weight*(u-p) -
        lossWeight*(inactiveBareLoss G S-inactiveBareLoss G P) +
        (2*weight-lossWeight+rho)*(b-(β+8*(k : Int))) := by
  have cap8 : 8 ≤ safeSetCap n := by omega
  let C : ℤ := safeSetCap n
  let D := liveDebt G P
  obtain ⟨x,xmem,least,largest⟩ :=
    exists_least_slack_max_excess (liveSet_nonempty_of_bad bad)
  have hx := (Finset.mem_filter.mp xmem).2
  let s := slackAt G P x
  let e := extraAt G P x
  let c := into (bare G) (inactiveVertices G) x
  have s0 : 0 ≤ s := slack_nonneg h4 cap x
  have e0 : 0 ≤ e := live_weight_nonneg h4 xmem
  have se : s + e ≤ C - 8 := by
    have h := into_nonneg (bare G) P x
    dsimp [s,e,C,slackAt,extraAt]
    omega
  have sLimit : s ≤ limit := by
    rcases selected with h | ⟨h, positive⟩
    · omega
    · rw [h]
      obtain ⟨Q,wQ,inside,_⟩ := hx
      exact least_slack_le_five cap14 (positive.trans_le ((excessFloor Q wQ).trans (energy_contains h4 wQ inside))) least
  have c0 : 0 ≤ c := into_nonneg _ _ _
  have contacts : s + e + c ≤ 6 := by
    have h : c ≤ into (bare G) P x := into_mono _ (w.walk.inactive_bare_budget h4).1 _
    dsimp [s,e,slackAt,extraAt]
    rw [cap14]
    omega
  have loss := inactiveBareLoss_erase (G := G) hx.mem
  change inactiveBareLoss G (P.erase x) = inactiveBareLoss G P + c at loss
  have avg : ((liveSet G P).card : ℤ) * s ≤ D - energy G P := by
    have h : (∑ _ ∈ liveSet G P, s) ≤ ∑ y ∈ liveSet G P, slackAt G P y :=
      Finset.sum_le_sum fun y hy => least y hy
    simpa [slack_sum, nsmul_eq_mul, D] using h
  have pick (m : ℤ) (pos : 0 < m) (size : m ≤ (liveSet G P).card)
      (b : ℤ) (low : b ≤ energy G P) : s ≤ (D - b) / m := by
    apply (Int.le_ediv_iff_mul_le pos).mpr
    rw [Int.mul_comm]
    have := Int.mul_le_mul_of_nonneg_right size s0
    omega
  have edebt : energy G P ≤ D := by
    have := Int.mul_nonneg (show 0 ≤ ((liveSet G P).card : ℤ) by omega) s0
    omega
  have pay : payAt G P x = 4 * C - 16 - 4 * s - 2 * e := payAt_eq_slack x
  have next := w.step hx least
  by_cases good : GraphColourable (restrict (markedGraph G) (P.erase x))
  · obtain ⟨Q,q,inside,_⟩ := hx
    have ord : order Q ≤ (liveSet G P).card := by
      unfold order gcount graphSupport
      apply Finset.card_le_card
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have h : y ∈ Q.support := hy
      exact Finset.mem_filter.mpr ⟨inside y h,Q,q,inside,h⟩
    have sz := (orderFloor Q q).trans ord
    have energyβ := (excessFloor Q q).trans (energy_contains h4 q inside)
    have chosen := pick (qFloor : ℤ) (by exact_mod_cast qPos) (by exact_mod_cast sz) β energyβ
    refine ⟨0,_,_,_,β,next,good,by simpa using sz,by simp,energyβ,
      energyβ.trans edebt,?_,(fun _ _ => rfl),?_⟩
    · rw [GeneralAllowance.allowanceAt, Nat.cast_sub cap8]
      simp only [Nat.cast_zero, zero_add, mul_zero, add_zero, mul_one, sub_self, sub_zero]
      change p + (4 * C - 16) - 2 * (C - 8 + (D - β) / (qFloor : ℤ))
        ≤ p + payAt G P x
      omega
    · intro weight lossWeight rho loss0 lossLe maxDepth gapLimit R capacity capStep grow initial transition depth count within
      have pay' : payAt G P x = 40-4*s-2*e := by
        dsimp [C] at pay
        rw [cap14] at pay
        exact pay
      have baseLower := initial (D-β) s e c (by omega) within s0
        (le_min sLimit chosen) e0 c0 contacts (by rw [pay']; omega)
      change _ ≤ weight*(p+payAt G P x-p) -
        lossWeight*(inactiveBareLoss G (P.erase x)-inactiveBareLoss G P) +
        (2*weight-lossWeight+rho)*(β-(β+8*(0 : Nat)))
      rw [loss, pay']
      push_cast
      linarith only [baseLower]
  · obtain ⟨k,S,u,v,b,walk,terminal,sz,base,low,tailDebt,paid,possible,coupled⟩ :=
      leastSlack_priced_suffix h4 cap cap14 qPos orderFloor degreePrice excessFloor selected
        next good
    let B := b + 8 + e
    obtain ⟨Q, wQ, insideQ, hitQ, priceQ⟩ := degreePrice hx
    have drop : energy G (P.erase x) + 8 + e ≤ energy G P :=
      priceQ.elim (energy_erase_with_extra h4 wQ insideQ hitQ)
        (energy_erase_of_degree_price h4 wQ insideQ hitQ)
    have new : B ≤ energy G P := by dsimp [B]; omega
    have shrink := liveSet_card_step hx
    have size : qFloor + (k + 1) ≤ (liveSet G P).card := by omega
    have chosen := pick (qFloor + 1 + k : ℕ)
      (by omega)
      (by exact_mod_cast (show
        qFloor + 1 + k ≤ (liveSet G P).card by omega)) B new
    have debt := w.walk.liveDebt_erase_inactive h4 cap hx
    change liveDebt G (P.erase x) ≤ D + ((safeSetCap n : Int)-8) - 2*(s+e)-c at debt
    rw [cap14] at debt
    have exactGap : liveDebt G (P.erase x) - b ≤ D-B+14-2*s-(c+e) := by
      dsimp [B]
      omega
    have gap : liveDebt G (P.erase x) - b ≤ D-B+(C : Int)-2*s := by
      dsimp [C]
      rw [cap14]
      omega
    have slope := Int.le_trans
      (Int.add_le_add_left (GeneralAllowance.allowanceAt_mono (safeSetCap n) qFloor qPos k _ _ gap) (2*s))
      (GeneralAllowance.allowanceAt_step (safeSetCap n) qFloor qPos k (D-B) s chosen)
    rw [show j + 1 + (k + 1) = j + (k + 1 + 1) by omega] at walk
    refine ⟨k+1,S,u,v,B,walk,terminal,size,?_,new,new.trans edebt,?_,?_,?_⟩
    · dsimp [B]
      omega
    · push_cast
      have lead : (4 * C - 16) * ((k : ℤ) + 1 + 1) =
          (4 * C - 16) * ((k : ℤ) + 1) + (4 * C - 16) := by rw [Int.mul_add, mul_one]
      change p + (4 * C - 16) * ((k : ℤ) + 1 + 1) -
        2 * (B - (β + 8 * ((k : ℤ) + 1))) -
        2 * GeneralAllowance.allowanceAt (safeSetCap n) qFloor (k+1) (D-B) ≤ u
      rw [lead]
      change p + payAt G P x + (4 * C - 16) * ((k : ℤ) + 1) -
        2 * (b - (β + 8 * (k : ℤ))) -
        2 * GeneralAllowance.allowanceAt (safeSetCap n) qFloor k (liveDebt G (P.erase x) - b) ≤ u at paid
      have baseShift : B - (β + 8 * ((k : ℤ) + 1)) = b - (β + 8 * (k : ℤ)) + e := by
        dsimp [B]
        omega
      rw [baseShift]
      omega
    · intro N count
      let g := (D-B).toNat
      let z := (B-(β+8*((k+1 : Nat) : Int))).toNat
      let et := e.toNat
      have gEq : (g : Int) = D-B := Int.toNat_of_nonneg (by omega)
      have zBack : B-(β+8*((k+1 : Nat) : Int)) = b-(β+8*(k : Int))+e := by
        dsimp [B]
        omega
      have zEq : (z : Int) = B-(β+8*((k+1 : Nat) : Int)) :=
        Int.toNat_of_nonneg (by omega)
      have eEq : (et : Int) = e := Int.toNat_of_nonneg e0
      change Order85Feasibility.feasible qFloor β (k+1) g z N = true
      by_cases big : qFloor+(k+1) ≤ g
      · simp [Order85Feasibility.feasible,big]
      have sZero : s = 0 := by
        have denom : 0 < ((qFloor+1+k : Nat) : Int) := by omega
        have lt : D-B < ((qFloor+1+k : Nat) : Int) := by omega
        have quotient := Int.ediv_eq_zero_of_lt (show 0 ≤ D-B by omega) lt
        rw [quotient] at chosen
        omega
      have future := possible (N-1) (by omega)
      have futureZ : (b-(β+8*(k : Int))).toNat = z-et := by omega
      rw [futureZ] at future
      have futureGap : (liveDebt G (P.erase x)-b).toNat ≤ g+14-et := by omega
      have tail := Order85Feasibility.feasible_mono futureGap (Nat.le_refl _) future
      apply Order85Feasibility.feasible_step (e := et) (by omega) (by omega) _ tail
      intro e5
      have estimate := zero_slack_energy_bound cap14 h4 cap sZero largest count
        (show e ≤ 5 by omega) e0
      have scaledGap : (5-e)*(D-energy G P) ≤ (5-e)*(D-B) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [gEq,zEq,eEq]
      push_cast
      linarith only [estimate, scaledGap, new]
    · intro weight lossWeight rho loss0 lossLe maxDepth gapLimit R capacity capStep grow initial transition depth count within
      have room : k < maxDepth := by omega
      have tailRoom : liveDebt G (P.erase x)-b ≤ gapLimit k := by
        have := grow k room
        change D-B ≤ gapLimit (k+1) at within
        omega
      have pay' : payAt G P x = 40-4*s-2*e := by
        dsimp [C] at pay
        rw [cap14] at pay
        exact pay
      have residue :
          (u-(p+payAt G P x)+2*(b-(β+8*(k : Int))))%4 =
            (u-p+2*(B-(β+8*((k+1 : Nat) : Int))))%4 := by
        rw [pay']
        dsimp [B]
        push_cast
        omega
      have tailCount : (liveSet G (P.erase x)).card ≤ capacity k := by
        have := capStep k room
        omega
      have tailBound := coupled rho loss0 lossLe maxDepth gapLimit R capacity capStep grow
        (fun g s e c g0 room s0 smax e0 c0 total h =>
          initial g s e c g0 room s0 smax e0 c0 total (h.trans residue))
        transition (by omega) tailCount tailRoom
      have energyBound := all_slack_energy_bound cap14 h4 cap least largest
      change energy G P ≤ ((liveSet G P).card : Int)*e+
        max 0 (5-s-e)*min ((liveSet G P).card : Int)
          (D-energy G P-((liveSet G P).card : Int)*s) at energyBound
      have minMono := min_le_min_left ((liveSet G P).card : Int)
        (show D-energy G P-((liveSet G P).card : Int)*s ≤
          D-B-((liveSet G P).card : Int)*s by omega)
      have scaled := Int.mul_le_mul_of_nonneg_left minMono (le_max_left 0 (5-s-e))
      have threshold : β+8*((k+1 : Nat) : Int) ≤ ((liveSet G P).card : Int)*e+
        max 0 (5-s-e)*min ((liveSet G P).card : Int) (D-B-((liveSet G P).card : Int)*s) := by
        have lower : β+8*((k+1 : Nat) : Int) ≤ B := by dsimp [B]; omega
        linarith only [lower,new,energyBound,scaled]
      have potential := transition k (D-B) (liveDebt G (P.erase x)-b)
        s e (c+e) (liveSet G P).card room (by omega) within (by omega) exactGap s0 chosen
        sLimit e0 (by omega) (by omega) size count (by omega) threshold
      change R k (liveDebt G (P.erase x)-b) ≤ weight*(u-(p+payAt G P x)) -
        lossWeight*(inactiveBareLoss G S-inactiveBareLoss G (P.erase x)) +
        (2*weight-lossWeight+rho)*(b-(β+8*(k : Int))) at tailBound
      change R (k+1) (D-B) ≤ weight*(u-p) -
        lossWeight*(inactiveBareLoss G S-inactiveBareLoss G P) +
        (2*weight-lossWeight+rho)*(B-(β+8*((k+1 : Nat) : Int)))
      rw [loss, pay'] at tailBound
      dsimp [B]
      push_cast
      linarith only [potential,tailBound]
termination_by (liveSet G P).card
decreasing_by have := liveSet_card_step hx; omega

/-- The root form keeps the auxiliary energy charge and the coupled
potential bound on the same walk as the ordinary payment. -/
theorem leastSlack_priced_walk
    (h4 : G.CliqueFree 4) (cap : graphCap G (safeSetCap n))
    (cap14 : safeSetCap n = 14) {qFloor : Nat} (qPos : 0 < qFloor)
    (floor : OrderFloor G qFloor) (degreePrice : LocalDegreePrice G)
    {β : Int} (excessFloor : ∀ Q, Witness G Q → β ≤ exc Q)
    {limit : Int} (selected : limit = 6 ∨ (limit = 5 ∧ 0 < β))
    (bad : ¬ Erdos151.General.Colourable G) :
    ∃ k S p a b, LeastSlackWalk G (k+1) S p a ∧
      GraphColourable (restrict (markedGraph G) S) ∧
      qFloor+k ≤ supportSize G ∧ β+8*(k : Int) ≤ b ∧
      b ≤ exc (J G) ∧ b ≤ graphDebt G (active G) ∧
      40*((k : Int)+1)-2*(b-(β+8*(k : Int))) -
        2*GeneralAllowance.allowanceAt 14 qFloor k (graphDebt G (active G)-b) ≤ p ∧
      (∀ N : Nat, supportSize G ≤ N →
        Order85Feasibility.feasible qFloor β k (graphDebt G (active G)-b).toNat
          (b-(β+8*(k : Int))).toNat N = true) ∧
      ∀ {weight lossWeight : Int} (rho : Int), 0 ≤ lossWeight → lossWeight ≤ weight →
      ∀ (maxDepth : Nat) (gapLimit : Nat → Int) (R : Nat → Int → Int) (capacity : Nat → Nat),
      (∀ i, i < maxDepth → capacity (i+1) ≤ capacity i+1) →
      (∀ i, i < maxDepth → gapLimit (i+1)+14 ≤ gapLimit i) →
      (∀ g s e c, 0 ≤ g → g ≤ gapLimit 0 → 0 ≤ s →
        s ≤ min limit (g/(qFloor : Int)) → 0 ≤ e → 0 ≤ c → s+e+c ≤ 6 →
        (40-4*s-2*e)%4 = (p+2*(b-(β+8*(k : Int))))%4 →
        R 0 g ≤ weight*(40-4*s-2*e)-lossWeight*c) →
      (∀ k g g' slack excess charge (h : Nat), k < maxDepth → 0 ≤ g → g ≤ gapLimit (k+1) →
        0 ≤ g' → g' ≤ g+14-2*slack-charge → 0 ≤ slack →
        slack ≤ g/((qFloor+1+k : Nat) : Int) → slack ≤ limit → 0 ≤ excess → excess ≤ charge → slack+charge ≤ 6 →
        qFloor+(k+1) ≤ h → h ≤ capacity (k+1) → (h : Int)*slack ≤ g →
        β+8*((k+1 : Nat) : Int) ≤
          (h : Int)*excess+max 0 (5-slack-excess)*min (h : Int) (g-(h : Int)*slack) →
        R (k+1) g ≤ weight*(40-4*slack)-lossWeight*charge+rho*excess+R k g') →
      k ≤ maxDepth → supportSize G ≤ capacity k → graphDebt G (active G)-b ≤ gapLimit k →
      R k (graphDebt G (active G)-b) ≤ weight*p-lossWeight*inactiveBareLoss G S +
        (2*weight-lossWeight+rho)*(b-(β+8*(k : Int))) := by
  have start : ¬ GraphColourable (restrict (markedGraph G) Finset.univ) := by
    rintro ⟨c,sym,good⟩
    exact bad ⟨c,sym,fun _ _ _ xy yz zx => good _ _ _
      ⟨xy,Finset.mem_univ _,Finset.mem_univ _⟩
      ⟨yz,Finset.mem_univ _,Finset.mem_univ _⟩
      ⟨zx,Finset.mem_univ _,Finset.mem_univ _⟩⟩
  have card : (liveSet G Finset.univ).card = supportSize G := by
    unfold supportSize gcount graphSupport
    congr 1 <;> ext x <;> simp [liveSet_univ]
  have loss : inactiveBareLoss G Finset.univ = 0 := by
    have eq (v : Fin n) : into (bare G) Finset.univ v = (graphBareDegree G v : Int) := by
      rw [into_card]
      rfl
    simp [inactiveBareLoss, eq]
  obtain ⟨k,S,p,a,b,w,terminal,size,low,energy,debt,paid,possible,coupled⟩ :=
    leastSlack_priced_suffix h4 cap cap14 qPos floor degreePrice excessFloor selected
      LeastSlackWalk.root start
  rw [card] at size possible coupled
  rw [energy_root] at energy
  rw [liveDebt_root] at debt paid possible coupled
  rw [cap14] at paid
  refine ⟨k,S,p,a,b,by simpa using w,terminal,size,low,energy,debt,by simpa using paid,possible,?_⟩
  intro weight lossWeight rho loss0 lossLe maxDepth gapLimit R capacity capStep grow initial transition depth count within
  simpa [loss] using coupled rho loss0 lossLe maxDepth gapLimit R capacity capStep grow
    (fun g s e c g0 gu s0 sb e0 c0 sum h =>
      initial g s e c g0 gu s0 sb e0 c0 sum (by simpa only [sub_zero] using h))
    transition depth count within

theorem leastSlack_coupled_suffix_with_feasibility
    (h4 : G.CliqueFree 4) (cap : graphCap G (safeSetCap n))
    (cap14 : safeSetCap n = 14) {qFloor : ℕ} (qPos : 0 < qFloor)
    (orderFloor : OrderFloor G qFloor)
    (degreePrice : LocalDegreePrice G) {β : ℤ}
    (excessFloor : ∀ Q, Witness G Q → β ≤ exc Q)
    {limit : Int} (selected : limit = 6 ∨ (limit = 5 ∧ 0 < β))
    {P : Finset (Fin n)} {j p a} (w : LeastSlackWalk G j P p a)
    (bad : ¬ GraphColourable (restrict (markedGraph G) P)) :
    ∃ k S u v b, LeastSlackWalk G (j + (k + 1)) S u v ∧
      GraphColourable (restrict (markedGraph G) S) ∧
      qFloor + k ≤ (liveSet G P).card ∧
      β + 8 * (k : ℤ) ≤ b ∧ b ≤ energy G P ∧ b ≤ liveDebt G P ∧
      p + (4 * (safeSetCap n : ℤ) - 16) * ((k : ℤ) + 1) -
        2 * (b - (β + 8 * (k : ℤ))) -
        2 * GeneralAllowance.allowanceAt (safeSetCap n) qFloor k (liveDebt G P - b) ≤ u ∧
      (∀ N : Nat, (liveSet G P).card ≤ N →
        Order85Feasibility.feasible qFloor β k (liveDebt G P-b).toNat
          (b-(β+8*(k : Int))).toNat N = true) ∧
      ∀ {weight lossWeight : Int}, 0 ≤ lossWeight → lossWeight ≤ weight →
      ∀ (maxDepth : Nat) (gapLimit : Nat → Int) (R : Nat → Int → Int),
      (∀ i, i < maxDepth → gapLimit (i+1)+14 ≤ gapLimit i) →
      (∀ g s e c, 0 ≤ g → g ≤ gapLimit 0 → 0 ≤ s →
        s ≤ min limit (g/(qFloor : Int)) → 0 ≤ e → 0 ≤ c → s+e+c ≤ 6 →
        (40-4*s-2*e)%4 = (u-p+2*(b-(β+8*(k : Int))))%4 →
        R 0 g ≤ weight*(40-4*s-2*e)-lossWeight*c) →
      (∀ k g g' slack charge, k < maxDepth → 0 ≤ g → g ≤ gapLimit (k+1) →
        0 ≤ g' → g' ≤ g+14-2*slack-charge → 0 ≤ slack →
        slack ≤ g/((qFloor+1+k : Nat) : Int) → slack ≤ limit → 0 ≤ charge → slack+charge ≤ 6 →
        R (k+1) g ≤ weight*(40-4*slack)-lossWeight*charge+R k g') →
      k ≤ maxDepth → liveDebt G P-b ≤ gapLimit k →
      R k (liveDebt G P-b) ≤ weight*(u-p) -
        lossWeight*(inactiveBareLoss G S-inactiveBareLoss G P) +
        (2*weight-lossWeight)*(b-(β+8*(k : Int))) := by
  obtain ⟨k,S,u,v,b,walk,terminal,size,lo,energy,debt,paid,possible,bound⟩ :=
    leastSlack_priced_suffix h4 cap cap14 qPos orderFloor degreePrice excessFloor selected w bad
  refine ⟨k,S,u,v,b,walk,terminal,size,lo,energy,debt,paid,possible,?_⟩
  intro weight lossWeight loss0 lossLe maxDepth gapLimit R grow initial transition depth within
  have univ (S : Finset (Fin n)) : S.card ≤ n := by
    simpa using Finset.card_le_card (Finset.subset_univ S)
  have caps (i : Nat) (_ : i < maxDepth) : n ≤ n+1 := by omega
  have result := bound 0 loss0 lossLe maxDepth gapLimit R (fun _ => n) caps grow initial
    (fun j g g' s e c h hj g0 gu g'0 step s0 sb slim e0 ec sum _ _ _ _ => by
      have hc : 0 ≤ c := by omega
      simpa using transition j g g' s c hj g0 gu g'0 step s0 sb slim hc sum)
    depth (univ _) within
  simpa using result

theorem leastSlack_coupled_walk_with_feasibility
    (h4 : G.CliqueFree 4) (cap : graphCap G (safeSetCap n))
    (cap14 : safeSetCap n = 14) {qFloor : Nat} (qPos : 0 < qFloor)
    (floor : OrderFloor G qFloor) (degreePrice : LocalDegreePrice G)
    {β : Int} (excessFloor : ∀ Q, Witness G Q → β ≤ exc Q)
    {limit : Int} (selected : limit = 6 ∨ (limit = 5 ∧ 0 < β))
    (bad : ¬ Erdos151.General.Colourable G) :
    ∃ k S p a b, LeastSlackWalk G (k+1) S p a ∧
      GraphColourable (restrict (markedGraph G) S) ∧
      qFloor+k ≤ supportSize G ∧ β+8*(k : Int) ≤ b ∧
      b ≤ exc (J G) ∧ b ≤ graphDebt G (active G) ∧
      40*((k : Int)+1)-2*(b-(β+8*(k : Int))) -
        2*GeneralAllowance.allowanceAt 14 qFloor k (graphDebt G (active G)-b) ≤ p ∧
      (∀ N : Nat, supportSize G ≤ N →
        Order85Feasibility.feasible qFloor β k (graphDebt G (active G)-b).toNat
          (b-(β+8*(k : Int))).toNat N = true) ∧
      ∀ {weight lossWeight : Int}, 0 ≤ lossWeight → lossWeight ≤ weight →
      ∀ (maxDepth : Nat) (gapLimit : Nat → Int) (R : Nat → Int → Int),
      (∀ i, i < maxDepth → gapLimit (i+1)+14 ≤ gapLimit i) →
      (∀ g s e c, 0 ≤ g → g ≤ gapLimit 0 → 0 ≤ s →
        s ≤ min limit (g/(qFloor : Int)) → 0 ≤ e → 0 ≤ c → s+e+c ≤ 6 →
        (40-4*s-2*e)%4 = (p+2*(b-(β+8*(k : Int))))%4 →
        R 0 g ≤ weight*(40-4*s-2*e)-lossWeight*c) →
      (∀ k g g' slack charge, k < maxDepth → 0 ≤ g → g ≤ gapLimit (k+1) →
        0 ≤ g' → g' ≤ g+14-2*slack-charge → 0 ≤ slack →
        slack ≤ g/((qFloor+1+k : Nat) : Int) → slack ≤ limit → 0 ≤ charge → slack+charge ≤ 6 →
        R (k+1) g ≤ weight*(40-4*slack)-lossWeight*charge+R k g') →
      k ≤ maxDepth → graphDebt G (active G)-b ≤ gapLimit k →
      R k (graphDebt G (active G)-b) ≤ weight*p-lossWeight*inactiveBareLoss G S +
        (2*weight-lossWeight)*(b-(β+8*(k : Int))) := by
  obtain ⟨k,S,p,a,b,walk,terminal,size,lo,energy,debt,paid,possible,bound⟩ :=
    leastSlack_priced_walk h4 cap cap14 qPos floor degreePrice excessFloor selected bad
  refine ⟨k,S,p,a,b,walk,terminal,size,lo,energy,debt,paid,possible,?_⟩
  intro weight lossWeight loss0 lossLe maxDepth gapLimit R grow initial transition depth within
  have card : supportSize G = (liveSet G Finset.univ).card := by
    unfold supportSize gcount graphSupport
    congr 1 <;> ext x <;> simp [liveSet_univ]
  have univ (S : Finset (Fin n)) : S.card ≤ n := by
    simpa using Finset.card_le_card (Finset.subset_univ S)
  have caps (i : Nat) (_ : i < maxDepth) : n ≤ n+1 := by omega
  have result := bound 0 loss0 lossLe maxDepth gapLimit R (fun _ => n) caps grow initial
    (fun j g g' s e c h hj g0 gu g'0 step s0 sb slim e0 ec sum _ _ _ _ => by
      have hc : 0 ≤ c := by omega
      simpa using transition j g g' s c hj g0 gu g'0 step s0 sb slim hc sum)
    depth (by rw [card]; exact univ _) within
  simpa using result

theorem leastSlack_coupled_suffix_with_residue
    (h4 : G.CliqueFree 4) (cap : graphCap G (safeSetCap n))
    (cap14 : safeSetCap n = 14) {qFloor : ℕ} (qPos : 0 < qFloor)
    (orderFloor : OrderFloor G qFloor)
    (degreePrice : LocalDegreePrice G) {β : ℤ}
    (excessFloor : ∀ Q, Witness G Q → β ≤ exc Q)
    {limit : Int} (selected : limit = 6 ∨ (limit = 5 ∧ 0 < β))
    {P : Finset (Fin n)} {j p a} (w : LeastSlackWalk G j P p a)
    (bad : ¬ GraphColourable (restrict (markedGraph G) P)) :
    ∃ k S u v b, LeastSlackWalk G (j + (k + 1)) S u v ∧
      GraphColourable (restrict (markedGraph G) S) ∧
      qFloor + k ≤ (liveSet G P).card ∧
      β + 8 * (k : ℤ) ≤ b ∧ b ≤ energy G P ∧ b ≤ liveDebt G P ∧
      p + (4 * (safeSetCap n : ℤ) - 16) * ((k : ℤ) + 1) -
        2 * (b - (β + 8 * (k : ℤ))) -
        2 * GeneralAllowance.allowanceAt (safeSetCap n) qFloor k (liveDebt G P - b) ≤ u ∧
      ∀ {weight lossWeight : Int}, 0 ≤ lossWeight → lossWeight ≤ weight →
      ∀ (maxDepth : Nat) (gapLimit : Nat → Int) (R : Nat → Int → Int),
      (∀ i, i < maxDepth → gapLimit (i+1)+14 ≤ gapLimit i) →
      (∀ g s e c, 0 ≤ g → g ≤ gapLimit 0 → 0 ≤ s →
        s ≤ min limit (g/(qFloor : Int)) → 0 ≤ e → 0 ≤ c → s+e+c ≤ 6 →
        (40-4*s-2*e)%4 = (u-p+2*(b-(β+8*(k : Int))))%4 →
        R 0 g ≤ weight*(40-4*s-2*e)-lossWeight*c) →
      (∀ k g g' slack charge, k < maxDepth → 0 ≤ g → g ≤ gapLimit (k+1) →
        0 ≤ g' → g' ≤ g+14-2*slack-charge → 0 ≤ slack →
        slack ≤ g/((qFloor+1+k : Nat) : Int) → slack ≤ limit → 0 ≤ charge → slack+charge ≤ 6 →
        R (k+1) g ≤ weight*(40-4*slack)-lossWeight*charge+R k g') →
      k ≤ maxDepth → liveDebt G P-b ≤ gapLimit k →
      R k (liveDebt G P-b) ≤ weight*(u-p) -
        lossWeight*(inactiveBareLoss G S-inactiveBareLoss G P) +
        (2*weight-lossWeight)*(b-(β+8*(k : Int))) := by
  obtain ⟨k,S,u,v,b,walk,terminal,size,lo,energy,debt,paid,_,bound⟩ :=
    leastSlack_coupled_suffix_with_feasibility h4 cap cap14 qPos orderFloor
      degreePrice excessFloor selected w bad
  exact ⟨k,S,u,v,b,walk,terminal,size,lo,energy,debt,paid,bound⟩

theorem leastSlack_coupled_walk_with_residue
    (h4 : G.CliqueFree 4) (cap : graphCap G (safeSetCap n))
    (cap14 : safeSetCap n = 14) {qFloor : Nat} (qPos : 0 < qFloor)
    (floor : OrderFloor G qFloor) (degreePrice : LocalDegreePrice G)
    {β : Int} (excessFloor : ∀ Q, Witness G Q → β ≤ exc Q)
    {limit : Int} (selected : limit = 6 ∨ (limit = 5 ∧ 0 < β))
    (bad : ¬ Erdos151.General.Colourable G) :
    ∃ k S p a b, LeastSlackWalk G (k+1) S p a ∧
      GraphColourable (restrict (markedGraph G) S) ∧
      qFloor+k ≤ supportSize G ∧ β+8*(k : Int) ≤ b ∧
      b ≤ exc (J G) ∧ b ≤ graphDebt G (active G) ∧
      40*((k : Int)+1)-2*(b-(β+8*(k : Int))) -
        2*GeneralAllowance.allowanceAt 14 qFloor k (graphDebt G (active G)-b) ≤ p ∧
      ∀ {weight lossWeight : Int}, 0 ≤ lossWeight → lossWeight ≤ weight →
      ∀ (maxDepth : Nat) (gapLimit : Nat → Int) (R : Nat → Int → Int),
      (∀ i, i < maxDepth → gapLimit (i+1)+14 ≤ gapLimit i) →
      (∀ g s e c, 0 ≤ g → g ≤ gapLimit 0 → 0 ≤ s →
        s ≤ min limit (g/(qFloor : Int)) → 0 ≤ e → 0 ≤ c → s+e+c ≤ 6 →
        (40-4*s-2*e)%4 = (p+2*(b-(β+8*(k : Int))))%4 →
        R 0 g ≤ weight*(40-4*s-2*e)-lossWeight*c) →
      (∀ k g g' slack charge, k < maxDepth → 0 ≤ g → g ≤ gapLimit (k+1) →
        0 ≤ g' → g' ≤ g+14-2*slack-charge → 0 ≤ slack →
        slack ≤ g/((qFloor+1+k : Nat) : Int) → slack ≤ limit → 0 ≤ charge → slack+charge ≤ 6 →
        R (k+1) g ≤ weight*(40-4*slack)-lossWeight*charge+R k g') →
      k ≤ maxDepth → graphDebt G (active G)-b ≤ gapLimit k →
      R k (graphDebt G (active G)-b) ≤ weight*p-lossWeight*inactiveBareLoss G S +
        (2*weight-lossWeight)*(b-(β+8*(k : Int))) := by
  obtain ⟨k,S,p,a,b,walk,terminal,size,lo,energy,debt,paid,_,bound⟩ :=
    leastSlack_coupled_walk_with_feasibility h4 cap cap14 qPos floor
      degreePrice excessFloor selected bad
  exact ⟨k,S,p,a,b,walk,terminal,size,lo,energy,debt,paid,bound⟩

theorem leastSlack_coupled_suffix_at_limit
    (h4 : G.CliqueFree 4) (cap : graphCap G (safeSetCap n))
    (cap14 : safeSetCap n = 14) {qFloor : ℕ} (qPos : 0 < qFloor)
    (orderFloor : OrderFloor G qFloor)
    (degreePrice : LocalDegreePrice G) {β : ℤ}
    (excessFloor : ∀ Q, Witness G Q → β ≤ exc Q)
    {limit : Int} (selected : limit = 6 ∨ (limit = 5 ∧ 0 < β))
    {P : Finset (Fin n)} {j p a} (w : LeastSlackWalk G j P p a)
    (bad : ¬ GraphColourable (restrict (markedGraph G) P)) :
    ∃ k S u v b, LeastSlackWalk G (j + (k + 1)) S u v ∧
      GraphColourable (restrict (markedGraph G) S) ∧
      qFloor + k ≤ (liveSet G P).card ∧
      β + 8 * (k : ℤ) ≤ b ∧ b ≤ energy G P ∧ b ≤ liveDebt G P ∧
      p + (4 * (safeSetCap n : ℤ) - 16) * ((k : ℤ) + 1) -
        2 * (b - (β + 8 * (k : ℤ))) -
        2 * GeneralAllowance.allowanceAt (safeSetCap n) qFloor k (liveDebt G P - b) ≤ u ∧
      ∀ {weight lossWeight : Int}, 0 ≤ lossWeight → lossWeight ≤ weight →
      ∀ (maxDepth : Nat) (gapLimit : Nat → Int) (R : Nat → Int → Int),
      (∀ i, i < maxDepth → gapLimit (i+1)+14 ≤ gapLimit i) →
      (∀ g, 0 ≤ g → g ≤ gapLimit 0 → R 0 g ≤ weight*(28-2*min limit (g/(qFloor : Int)))) →
      (∀ k g g' slack charge, k < maxDepth → 0 ≤ g → g ≤ gapLimit (k+1) →
        0 ≤ g' → g' ≤ g+14-2*slack-charge → 0 ≤ slack →
        slack ≤ g/((qFloor+1+k : Nat) : Int) → slack ≤ limit → 0 ≤ charge → slack+charge ≤ 6 →
        R (k+1) g ≤ weight*(40-4*slack)-lossWeight*charge+R k g') →
      k ≤ maxDepth → liveDebt G P-b ≤ gapLimit k →
      R k (liveDebt G P-b) ≤ weight*(u-p) -
        lossWeight*(inactiveBareLoss G S-inactiveBareLoss G P) +
        (2*weight-lossWeight)*(b-(β+8*(k : Int))) := by
  obtain ⟨k,S,u,v,b,walk,terminal,size,lo,energy,debt,paid,coupled⟩ :=
    leastSlack_coupled_suffix_with_residue h4 cap cap14 qPos orderFloor degreePrice
      excessFloor selected w bad
  refine ⟨k,S,u,v,b,walk,terminal,size,lo,energy,debt,paid,?_⟩
  intro weight lossWeight loss0 lossLe maxDepth gapLimit R grow initial transition depth within
  exact coupled loss0 lossLe maxDepth gapLimit R grow
    (fun g s e c g0 gu s0 sb e0 c0 sum _ => by
      have pay : 28-2*min limit (g/(qFloor : Int)) ≤ 40-4*s-2*e-2*c := by omega
      have scaled := Int.mul_le_mul_of_nonneg_left pay (loss0.trans lossLe)
      have saved := Int.mul_nonneg (show 0 ≤ 2*weight-lossWeight by omega) c0
      linarith only [initial g g0 gu, scaled, saved])
    transition depth within

theorem leastSlack_coupled_walk_at_limit
    (h4 : G.CliqueFree 4) (cap : graphCap G (safeSetCap n))
    (cap14 : safeSetCap n = 14) {qFloor : Nat} (qPos : 0 < qFloor)
    (floor : OrderFloor G qFloor) (degreePrice : LocalDegreePrice G)
    {β : Int} (excessFloor : ∀ Q, Witness G Q → β ≤ exc Q)
    {limit : Int} (selected : limit = 6 ∨ (limit = 5 ∧ 0 < β))
    (bad : ¬ Erdos151.General.Colourable G) :
    ∃ k S p a b, LeastSlackWalk G (k+1) S p a ∧
      GraphColourable (restrict (markedGraph G) S) ∧
      qFloor+k ≤ supportSize G ∧ β+8*(k : Int) ≤ b ∧
      b ≤ exc (J G) ∧ b ≤ graphDebt G (active G) ∧
      40*((k : Int)+1)-2*(b-(β+8*(k : Int))) -
        2*GeneralAllowance.allowanceAt 14 qFloor k (graphDebt G (active G)-b) ≤ p ∧
      ∀ {weight lossWeight : Int}, 0 ≤ lossWeight → lossWeight ≤ weight →
      ∀ (maxDepth : Nat) (gapLimit : Nat → Int) (R : Nat → Int → Int),
      (∀ i, i < maxDepth → gapLimit (i+1)+14 ≤ gapLimit i) →
      (∀ g, 0 ≤ g → g ≤ gapLimit 0 → R 0 g ≤ weight*(28-2*min limit (g/(qFloor : Int)))) →
      (∀ k g g' slack charge, k < maxDepth → 0 ≤ g → g ≤ gapLimit (k+1) →
        0 ≤ g' → g' ≤ g+14-2*slack-charge → 0 ≤ slack →
        slack ≤ g/((qFloor+1+k : Nat) : Int) → slack ≤ limit → 0 ≤ charge → slack+charge ≤ 6 →
        R (k+1) g ≤ weight*(40-4*slack)-lossWeight*charge+R k g') →
      k ≤ maxDepth → graphDebt G (active G)-b ≤ gapLimit k →
      R k (graphDebt G (active G)-b) ≤ weight*p-lossWeight*inactiveBareLoss G S +
        (2*weight-lossWeight)*(b-(β+8*(k : Int))) := by
  obtain ⟨k,S,p,a,b,walk,terminal,size,lo,energy,debt,paid,coupled⟩ :=
    leastSlack_coupled_walk_with_residue h4 cap cap14 qPos floor degreePrice
      excessFloor selected bad
  refine ⟨k,S,p,a,b,walk,terminal,size,lo,energy,debt,paid,?_⟩
  intro weight lossWeight loss0 lossLe maxDepth gapLimit R grow initial transition depth within
  exact coupled loss0 lossLe maxDepth gapLimit R grow
    (fun g s e c g0 gu s0 sb e0 c0 sum _ => by
      have pay : 28-2*min limit (g/(qFloor : Int)) ≤ 40-4*s-2*e-2*c := by omega
      have scaled := Int.mul_le_mul_of_nonneg_left pay (loss0.trans lossLe)
      have saved := Int.mul_nonneg (show 0 ≤ 2*weight-lossWeight by omega) c0
      linarith only [initial g g0 gu, scaled, saved])
    transition depth within

/-- The original six-slack suffix interface. -/
theorem leastSlack_coupled_suffix_at_floor
    (h4 : G.CliqueFree 4) (cap : graphCap G (safeSetCap n))
    (cap14 : safeSetCap n = 14) {qFloor : ℕ} (qPos : 0 < qFloor)
    (orderFloor : OrderFloor G qFloor)
    (degreePrice : LocalDegreePrice G) {β : ℤ}
    (excessFloor : ∀ Q, Witness G Q → β ≤ exc Q)
    {P : Finset (Fin n)} {j p a} (w : LeastSlackWalk G j P p a)
    (bad : ¬ GraphColourable (restrict (markedGraph G) P)) :
    ∃ k S u v b, LeastSlackWalk G (j + (k + 1)) S u v ∧
      GraphColourable (restrict (markedGraph G) S) ∧
      qFloor + k ≤ (liveSet G P).card ∧
      β + 8 * (k : ℤ) ≤ b ∧ b ≤ energy G P ∧ b ≤ liveDebt G P ∧
      p + (4 * (safeSetCap n : ℤ) - 16) * ((k : ℤ) + 1) -
        2 * (b - (β + 8 * (k : ℤ))) -
        2 * GeneralAllowance.allowanceAt (safeSetCap n) qFloor k (liveDebt G P - b) ≤ u ∧
      ∀ {weight lossWeight : Int}, 0 ≤ lossWeight → lossWeight ≤ weight →
      ∀ (maxDepth : Nat) (gapLimit : Nat → Int) (R : Nat → Int → Int),
      (∀ i, i < maxDepth → gapLimit (i+1)+14 ≤ gapLimit i) →
      (∀ g, 0 ≤ g → g ≤ gapLimit 0 → R 0 g ≤ weight*(28-2*min 6 (g/(qFloor : Int)))) →
      (∀ k g g' slack charge, k < maxDepth → 0 ≤ g → g ≤ gapLimit (k+1) →
        0 ≤ g' → g' ≤ g+14-2*slack-charge → 0 ≤ slack →
        slack ≤ g/((qFloor+1+k : Nat) : Int) → 0 ≤ charge → slack+charge ≤ 6 →
        R (k+1) g ≤ weight*(40-4*slack)-lossWeight*charge+R k g') →
      k ≤ maxDepth → liveDebt G P-b ≤ gapLimit k →
      R k (liveDebt G P-b) ≤ weight*(u-p) -
        lossWeight*(inactiveBareLoss G S-inactiveBareLoss G P) +
        (2*weight-lossWeight)*(b-(β+8*(k : Int))) := by
  obtain ⟨k,S,u,v,b,walk,terminal,size,lo,energy,debt,paid,bound⟩ :=
    leastSlack_coupled_suffix_at_limit h4 cap cap14 qPos orderFloor degreePrice
      excessFloor (limit := 6) (Or.inl rfl) w bad
  refine ⟨k,S,u,v,b,walk,terminal,size,lo,energy,debt,paid,?_⟩
  intro weight loss loss0 lossLe maxDepth gapLimit R grow initial transition depth within
  exact bound loss0 lossLe maxDepth gapLimit R grow initial
    (fun j g g' s c hj g0 gu g'0 step s0 sb _ c0 sum =>
      transition j g g' s c hj g0 gu g'0 step s0 sb c0 sum) depth within

/-- The original six-slack rooted walk interface. -/
theorem leastSlack_coupled_walk_at_floor
    (h4 : G.CliqueFree 4) (cap : graphCap G (safeSetCap n))
    (cap14 : safeSetCap n = 14) {qFloor : Nat} (qPos : 0 < qFloor)
    (floor : OrderFloor G qFloor) (degreePrice : LocalDegreePrice G)
    {β : Int} (excessFloor : ∀ Q, Witness G Q → β ≤ exc Q)
    (bad : ¬ Erdos151.General.Colourable G) :
    ∃ k S p a b, LeastSlackWalk G (k+1) S p a ∧
      GraphColourable (restrict (markedGraph G) S) ∧
      qFloor+k ≤ supportSize G ∧ β+8*(k : Int) ≤ b ∧
      b ≤ exc (J G) ∧ b ≤ graphDebt G (active G) ∧
      40*((k : Int)+1)-2*(b-(β+8*(k : Int))) -
        2*GeneralAllowance.allowanceAt 14 qFloor k (graphDebt G (active G)-b) ≤ p ∧
      ∀ {weight lossWeight : Int}, 0 ≤ lossWeight → lossWeight ≤ weight →
      ∀ (maxDepth : Nat) (gapLimit : Nat → Int) (R : Nat → Int → Int),
      (∀ i, i < maxDepth → gapLimit (i+1)+14 ≤ gapLimit i) →
      (∀ g, 0 ≤ g → g ≤ gapLimit 0 → R 0 g ≤ weight*(28-2*min 6 (g/(qFloor : Int)))) →
      (∀ k g g' slack charge, k < maxDepth → 0 ≤ g → g ≤ gapLimit (k+1) →
        0 ≤ g' → g' ≤ g+14-2*slack-charge → 0 ≤ slack →
        slack ≤ g/((qFloor+1+k : Nat) : Int) → 0 ≤ charge → slack+charge ≤ 6 →
        R (k+1) g ≤ weight*(40-4*slack)-lossWeight*charge+R k g') →
      k ≤ maxDepth → graphDebt G (active G)-b ≤ gapLimit k →
      R k (graphDebt G (active G)-b) ≤ weight*p-lossWeight*inactiveBareLoss G S +
        (2*weight-lossWeight)*(b-(β+8*(k : Int))) := by
  obtain ⟨k,S,p,a,b,walk,terminal,size,lo,energy,debt,paid,bound⟩ :=
    leastSlack_coupled_walk_at_limit h4 cap cap14 qPos floor degreePrice
      excessFloor (limit := 6) (Or.inl rfl) bad
  refine ⟨k,S,p,a,b,walk,terminal,size,lo,energy,debt,paid,?_⟩
  intro weight loss loss0 lossLe maxDepth gapLimit R grow initial transition depth within
  exact bound loss0 lossLe maxDepth gapLimit R grow initial
    (fun j g g' s c hj g0 gu g'0 step s0 sb _ c0 sum =>
      transition j g g' s c hj g0 gu g'0 step s0 sb c0 sum) depth within

/-- Initial inactive bare degree follows from the exact width slack
and the pure excess above the inactive degree threshold. -/
theorem inactive_bare_degree_bound {n : ℕ} (G : SimpleGraph (Fin n)) :
    ((inactiveVertices G).card : Int) * ((safeSetCap n : Int)-4) +
      (∑ v : Fin n, graphPureExcess G (active G) v) ≤
      (∑ v ∈ inactiveVertices G, (graphBareDegree G v : Int)) +
        graphWidthSlack G (active G) := by
  unfold inactiveVertices graphSupport graphWidthSlack
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  by_cases h : active G v
  · simp [h, graphPureExcess]
  · simp only [h, not_false_eq_true, if_true, if_false, graphPureExcess]
    have deg := degree_partition G v
    change graphDegree G v = graphBareDegree G v + graphMarkedDegree G v at deg
    by_cases hi : (graphDegree G v : Int) ≤ (safeSetCap n : Int)-4
    · rw [max_eq_left (by omega : (graphDegree G v : Int) - ((safeSetCap n : Int)-4) ≤ 0),
        max_eq_right (by omega : 0 ≤ (safeSetCap n : Int)-4 - graphDegree G v)]
      omega
    · rw [max_eq_right (by omega : 0 ≤ (graphDegree G v : Int) - ((safeSetCap n : Int)-4)),
        max_eq_left (by omega : (safeSetCap n : Int)-4 - graphDegree G v ≤ 0)]
      omega

/-- Lift the comparison charge and coupled payment to the relaxed
numerical endpoint. The three relaxations are monotone because the
inactive-degree coefficient is between zero and the width coefficient. -/
theorem coupled_relaxed_endpoint {weight lossWeight base E D X Y L J S p z R charge W inactiveBase : Int}
    (loss0 : 0 ≤ lossWeight) (lossLe : lossWeight ≤ weight)
    (excess : E ≤ D) (pure : X ≤ Y) (slack : 0 ≤ L)
    (width : W = base+E+2*X-2*D-L)
    (comparison : charge+lossWeight*S+weight*p ≤ weight*W)
    (bare : S ≥ inactiveBase+X-(D-E)-L-J)
    (paid : R ≤ weight*p-lossWeight*J+(2*weight-lossWeight)*z) :
    charge+lossWeight*(inactiveBase+Y)+R-(2*weight-lossWeight)*z ≤ weight*(base+2*Y-D) := by
  have hb := Int.mul_le_mul_of_nonneg_left bare loss0
  have edge := Int.mul_nonneg (show 0 ≤ weight-lossWeight by omega) (show 0 ≤ D-E by omega)
  have trim := Int.mul_nonneg (show 0 ≤ weight-lossWeight by omega) slack
  have pure' := Int.mul_nonneg (show 0 ≤ 2*weight-lossWeight by omega) (show 0 ≤ Y-X by omega)
  rw [width] at comparison
  linarith only [hb, edge, trim, pure', comparison, paid]

/-- Express raw host width using the same contact variables as the walk. -/
theorem raw_width_contact_eq {n : Nat} (G : SimpleGraph (Fin n)) :
    graphWidth G = widthBase n+exc (J G)+2*(∑ x : Fin n, graphPureExcess G (active G) x)-
      2*graphDebt G (active G)-(graphWidthSlack G (active G)-graphCrossingMarks G (active G)) := by
  have h := graph_width_contact_identity G (active G)
  rw [graphMarkedExcess_eq_induced_add_crossing, graphInducedExcess_active_eq] at h
  omega

/-- The normalized mixed comparison inequality puts both terminal
comparison graphs on the same width and bare-incidence budget. -/
theorem raw_terminal_coupled_comparison_sides {n m : Nat} {G : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4)
    (cap : graphCap G (safeSetCap n)) (cap14 : safeSetCap n = 14)
    {P : Finset (Fin n)} {j p credit c} (w : Walk G j P p credit)
    (good : GoodColouring (restrict (markedGraph G) P) c)
    (size : P.card = m) {F : Nat → Nat}
    (closed : ∀ d, d ≤ 14 → d < m → GeneralAllowance.ComparisonEdgeFloor (N := n) 13 (m-d-1) (F d))
    {a u t v : Int} (slopes : a ≤ t)
    (mainLine : ∀ d : Nat, d ≤ 14 → d < m → a*d+u ≤ (d : Int)*d+F d)
    (inactiveLine : ∀ d : Nat, d ≤ 14 → d < m → t*d+v ≤ (d : Int)*d+F d) :
    let I : Int := (inactiveVertices G).card
    let S := ∑ x ∈ inactiveVertices G, into (bare G) P x
    (∀ b : Bool, (m : Int)*u+(v-u)*I+(t-a)*S ≤
      ((m : Int)-2*a)*GeneralAllowance.graphEdgeCount (side (untrimmed good) b)) ∧
    2*(GeneralAllowance.graphEdgeCount (side (untrimmed good) false)+
      GeneralAllowance.graphEdgeCount (side (untrimmed good) true))+p ≤
      widthBase n+exc (J G)+2*(∑ x : Fin n, graphPureExcess G (active G) x)-
        2*graphDebt G (active G)-(graphWidthSlack G (active G)-graphCrossingMarks G (active G)) := by
  dsimp only
  let I := inactiveVertices G
  let S := ∑ x ∈ I, into (bare G) P x
  let X := ∑ x : Fin n, graphPureExcess G (active G) x
  let D := graphDebt G (active G)
  let E := exc (J G)
  let M := graphCrossingMarks G (active G)
  let Ls := graphWidthSlack G (active G)-M
  let W := widthBase n+E+2*X-2*D-Ls
  let weight := (m : Int)-2*a
  have sub := (w.inactive_bare_budget h4).1
  have one (b : Bool) :
      (m : Int)*u+(v-u)*(I.card : Int)+(t-a)*S ≤
        weight*GeneralAllowance.graphEdgeCount (side (untrimmed good) b) := by
    let H := side (untrimmed good) b
    let bonus (x : Fin n) : Int :=
      if x ∈ I then (t-a)*(graphDegree H x : Int)+(v-u) else 0
    have degree (x : Fin n) (hx : x ∈ I) :
        into (bare G) P x ≤ (graphDegree H x : Int) := by
      rw [into_card]
      exact_mod_cast (Finset.card_le_card (s := P.filter ((bare G).Adj x))
        (t := Finset.univ.filter (H.Adj x)) fun y hy => by
          obtain ⟨hyP, edge⟩ := Finset.mem_filter.mp hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl edge, sub hx, hyP⟩)
    have bonusBound : (t-a)*S+(v-u)*(I.card : Int) ≤ ∑ x ∈ P, bonus x := by
      have sum : S ≤ ∑ x ∈ I, (graphDegree H x : Int) :=
        Finset.sum_le_sum fun x hx => degree x hx
      have scaled := Int.mul_le_mul_of_nonneg_left sum (by omega : 0 ≤ t-a)
      unfold bonus
      rw [← Finset.sum_filter]
      have eq : P.filter (· ∈ I) = I := by
        ext x
        exact ⟨fun h => (Finset.mem_filter.mp h).2,
          fun h => Finset.mem_filter.mpr ⟨sub h,h⟩⟩
      rw [eq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      linarith only [scaled]
    have capSide : ∀ T : Finset (Fin n), T ⊆ P → H.IsIndepSet T → T.card ≤ 14 := by
      intro T inc ind
      rw [← cap14]
      exact side_cap (untrimmed good) b cap T inc ind
    have sideBound := comparison_supporting_line_with_bonus
      (b := F) (slope := a) (intercept := u)
      size (side_triangleFree (untrimmed good) b) (fun {_ _} e => e.2) capSide closed bonus
      (by
        intro x _ hd hm
        by_cases hx : x ∈ I
        · simp only [bonus, hx, if_true]
          linarith only [inactiveLine _ hd hm]
        · simpa [bonus, hx] using mainLine _ hd hm)
    change a*(2*GeneralAllowance.graphEdgeCount H)+(m : Int)*u+(∑ x ∈ P, bonus x) ≤
      (m : Int)*GeneralAllowance.graphEdgeCount H at sideBound
    change _ ≤ weight*GeneralAllowance.graphEdgeCount H
    dsimp [weight]
    linarith only [sideBound, bonusBound]
  have width := raw_terminal_width w good
  rw [raw_width_contact_eq] at width
  have credit0 := (accounting w).2.2.1
  exact ⟨one, by omega⟩

/-- Compatibility form of the terminal comparison bound. -/
theorem terminal_coupled_comparison_sides {n m : Nat} {G : SimpleGraph (Fin n)}
    {r : Fin n → Nat} {L : Links G r} (h4 : G.CliqueFree 4)
    (cap : graphCap G (safeSetCap n)) (cap14 : safeSetCap n = 14)
    (stop : NoSigning G) (ret : Retained L)
    {P : Finset (Fin n)} {j p credit c} (w : Walk G j P p credit)
    (good : GoodColouring (restrict (markedGraph G) P) c)
    (size : P.card = m) {F : Nat → Nat}
    (closed : ∀ d, d ≤ 14 → d < m → GeneralAllowance.ComparisonEdgeFloor (N := n) 13 (m-d-1) (F d))
    {a u t v : Int} (slopes : a ≤ t) (weight0 : 0 ≤ (m : Int)-2*a)
    (mainLine : ∀ d : Nat, d ≤ 14 → d < m → a*d+u ≤ (d : Int)*d+F d)
    (inactiveLine : ∀ d : Nat, d ≤ 14 → d < m → t*d+v ≤ (d : Int)*d+F d) :
    let I : Int := (inactiveVertices G).card
    let S := ∑ x ∈ inactiveVertices G, into (bare G) P x
    (∀ b : Bool, (m : Int)*u+(v-u)*I+(t-a)*S ≤
      ((m : Int)-2*a)*GeneralAllowance.graphEdgeCount (side (untrimmed good) b)) ∧
    2*(GeneralAllowance.graphEdgeCount (side (untrimmed good) false)+
      GeneralAllowance.graphEdgeCount (side (untrimmed good) true))+p ≤
      widthBase n+exc (J G)+2*(∑ x : Fin n, graphPureExcess G (active G) x)-
        2*graphDebt G (active G)-(graphWidthSlack G (active G)-graphCrossingMarks G (active G)) := by
  exact raw_terminal_coupled_comparison_sides h4 cap cap14 w good size closed slopes
    mainLine inactiveLine

/-- Sum the two individual comparison charges and apply terminal width. -/
theorem terminal_coupled_comparison {n m : Nat} {G : SimpleGraph (Fin n)}
    {r : Fin n → Nat} {L : Links G r} (h4 : G.CliqueFree 4)
    (cap : graphCap G (safeSetCap n)) (cap14 : safeSetCap n = 14)
    (stop : NoSigning G) (ret : Retained L)
    {P : Finset (Fin n)} {j p credit c} (w : Walk G j P p credit)
    (good : GoodColouring (restrict (markedGraph G) P) c)
    (size : P.card = m) {F : Nat → Nat}
    (closed : ∀ d, d ≤ 14 → d < m → GeneralAllowance.ComparisonEdgeFloor (N := n) 13 (m-d-1) (F d))
    {a u t v : Int} (slopes : a ≤ t) (weight0 : 0 ≤ (m : Int)-2*a)
    (mainLine : ∀ d : Nat, d ≤ 14 → d < m → a*d+u ≤ (d : Int)*d+F d)
    (inactiveLine : ∀ d : Nat, d ≤ 14 → d < m → t*d+v ≤ (d : Int)*d+F d) :
    let I : Int := (inactiveVertices G).card
    let S := ∑ x ∈ inactiveVertices G, into (bare G) P x
    let X := ∑ x : Fin n, graphPureExcess G (active G) x
    let D := graphDebt G (active G)
    let E := exc (J G)
    let L := graphWidthSlack G (active G)-graphCrossingMarks G (active G)
    let W := widthBase n+E+2*X-2*D-L
    4*((m : Int)*u+(v-u)*I)+4*(t-a)*S+((m : Int)-2*a)*p ≤ ((m : Int)-2*a)*W := by
  dsimp only
  obtain ⟨one, width⟩ := terminal_coupled_comparison_sides h4 cap cap14 stop ret w good
    size closed slopes weight0 mainLine inactiveLine
  have left := one false
  have right := one true
  have scaled := Int.mul_le_mul_of_nonneg_left width weight0
  linarith only [scaled,left,right]

end PaidDeletion

/-- The contact estimate, induced-width price and two-unit allowance
bound reduce the endpoint test to a single integer budget per depth.
The budget no longer quantifies over actual debt or the auxiliary b. -/
theorem contact_endpoint_of_envelope {n : ℕ} {G : SimpleGraph (Fin n)}
    {r : Fin n → ℕ} {L : Links G r} (hn : 67 ≤ n) (ret : Retained L)
    (stop : NoSigning G) (done : Complete G) (src : ContactSources n G r)
    (bad : Bad G) (cap8 : 8 ≤ safeSetCap n) {q : ℕ} (qPos : 0 < q)
    (orderFloor : OrderFloor G q) (degreePrice : PaidDeletion.LocalDegreePrice G)
    {β : ℤ} (excessFloor : ∀ Q, Witness G Q → β ≤ exc Q)
    (floor : ℕ → ℕ)
    (comparison : ∀ k, k+1 ≤ n → q+k ≤ supportSize G →
      β + 8 * (k : ℤ) ≤ exc (J G) →
      GeneralAllowance.ComparisonEdgeFloor (N := n) (safeSetCap n)
        (n - (k+1)) (floor (n - (k+1))))
    (budget : ∀ k, k+1 ≤ n → q+k ≤ supportSize G → β + 8 * (k : ℤ) ≤ exc (J G) →
      widthBase n + ((contactRhs n : ℤ) - 4 * (β + 8 * (k : ℤ))) / (safeSetCap n : ℤ) <
        4 * (floor (n - (k+1)) : ℤ) + (4 * (safeSetCap n : ℤ) - 16) * ((k : ℤ) + 1) +
          2 * (β + 8 * (k : ℤ)) - 2 * GeneralAllowance.allowanceEnvelope (safeSetCap n) q k) :
    False := by
  let C : ℤ := safeSetCap n
  let D := graphDebt G (active G)
  let X := ∑ v : Fin n, graphPureExcess G (active G) v
  let U := 3 * (widthBase n + exc (J G) + 2 * X - 2 * D)
  have price : GeneralAllowance.EndpointPrice (PaidDeletion.widthScore G r) U := by
    simpa only [U, D, X, graphInducedExcess_active_eq] using
      reduced_endpoint_price_induced stop ret
  have contact := contact_inputs_inequality hn bad.free done ret src
  have contact' : (2*C)*X + (C+4)*D ≤ (contactRhs n : ℤ) := by
    unfold contactCoeffX contactCoeffD at contact
    push_cast at contact
    exact contact
  have energy := PaidDeletion.initial_energy_le_debt bad.free bad.safeCap
  apply PaidDeletion.leastSlack_endpoint_of_floors ret stop bad.free bad.safeCap cap8
    qPos orderFloor degreePrice excessFloor bad.bad price floor comparison
  intro k b depth size blo bhi bdebt
  let base := β + 8 * (k : ℤ)
  have baseD : base ≤ D := by omega
  have algebra : (2*C)*X + (C+4)*D = C*(D+2*X) + 4*D := by ring
  have quot : D + 2*X ≤ ((contactRhs n : ℤ) - 4*base) / C := by
    apply (Int.le_ediv_iff_mul_le (show 0 < C by dsimp [C]; omega)).mpr
    rw [algebra] at contact'
    rw [Int.mul_comm]
    omega
  have envelope := GeneralAllowance.allowanceAt_le_envelope (safeSetCap n) q qPos k
    (D-b) (by omega)
  have numeric := budget k depth size (blo.trans bhi)
  change widthBase n + ((contactRhs n : ℤ) - 4*base) / C <
    4 * (floor (n-(k+1)) : ℤ) + (4*C-16)*((k : ℤ)+1) + 2*base -
      2 * GeneralAllowance.allowanceEnvelope (safeSetCap n) q k at numeric
  change U < 3 * (4 * (floor (n-(k+1)) : ℤ) +
    ((4*C-16)*((k : ℤ)+1) - 2*(b-base) -
      2*GeneralAllowance.allowanceAt (safeSetCap n) q k (D-b)))
  dsimp [U]
  omega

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

/-- Same-walk contradiction for a host: terminal width, endpoint price, and
required payment cannot all hold at the same deletion walk. -/
theorem paymentContradiction {n : ℕ} {_G : SimpleGraph (Fin n)}
    {W U e0 e1 p : ℤ}
    (terminal_width : Erdos151.GeneralAllowance.TerminalWidth W e0 e1 p)
    (endpoint_price : Erdos151.GeneralAllowance.EndpointPrice W U)
    (required_payment : Erdos151.GeneralAllowance.RequiredPayment U e0 e1 p) :
    False :=
  Erdos151.GeneralAllowance.same_walk_contradiction terminal_width endpoint_price
    required_payment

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
the endpoint structural conditions, the retained contact inputs, the
parametric contact estimate. -/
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
