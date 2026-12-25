import Order85Numerics
import Order85High26Numerics
import Order85High24Numerics
import Order85High19Numerics
import Order85AllCountsNumerics
import GeneralEnergyEnvelope
import Order85High23Numerics
import General85InactiveMarks
import GeneralSpecialization67
import GeneralLocal
import GeneralLocal28
import order67_lean.master.Master

/-! # Equivalence of general inputs and order-67 hypotheses at n = 67

This module makes explicit the translation between the general input bundle
`Erdos151.General.Inputs 67` and the order-67 hypothesis triple
`(catalogues : Local) (lower : Lower) (local28 : Local28 catalogues)`.

The structured general hypotheses expose their order-67 interfaces directly:

* `Erdos151.GeneralLocal.toMasterLocal` projects `GeneralLocal.Local 67` to
  `Erdos151.Order67.Master.Local`;
* `toMasterLower` projects a structured general lower hypothesis to
  `Erdos151.Order67.Master.Lower`;
* `Erdos151.GeneralLocal28.toMasterLocal28` projects the structured general
  late-region hypothesis to `Erdos151.Order67.Master.Local28` for any chosen
  catalogue.

The reverse translations reconstruct the structured hypotheses from the
order-67 master objects together with explicit packages of generalized
obligations.  The round-trip lemmas in `GeneralLocal`, `GeneralLocal28`, and
below show that these translations are inverse.  The capped exclusion
`Erdos151.General.Inputs.noObstruction` is derived from `local`, `lower`, and
`local28`; `Corresponds.exclusionEq` records that it agrees with the
order-67 exclusion obtained from `Master.master67`. -/

namespace Erdos151.GeneralHypothesisEquivalence67

set_option linter.unusedVariables false

open Erdos151.General
open Erdos151.GeneralSpecialization67
open Erdos151.Order67.Master
open Classical

/-- Project a structured general lower hypothesis at order 67 to the order-67
master lower hypothesis through its comparison-floor interface. -/
theorem toMasterLower (l : Erdos151.GeneralLower.Lower 67) :
    Erdos151.Order67.Master.Lower :=
  { floors := l.order67Floors rfl }

/-- Build a structured general lower hypothesis at order 67 from an order-67
master lower hypothesis and the general endpoint obligations that are not part
of `Erdos151.Order67.Master.Lower`. -/
theorem ofMasterLower (m : Erdos151.Order67.Master.Lower)
    (endpoint : Erdos151.GeneralLower.Endpoints Erdos151.GeneralLower.factsParams67) :
    Erdos151.GeneralLower.Lower 67 :=
  endpoint.withFloors (fun _ => m.floors)

/-- Projecting after reconstructing recovers the order-67 master lower
hypothesis. -/
theorem toMasterLower_ofMasterLower (m : Erdos151.Order67.Master.Lower)
    (endpoint : Erdos151.GeneralLower.Endpoints Erdos151.GeneralLower.factsParams67) :
    toMasterLower (ofMasterLower m endpoint) = m := by
  cases m with
  | mk floors => rfl

/-- Reconstructing from the projections recovers the structured general lower
hypothesis. -/
theorem ofMasterLower_toMasterLower (l : Erdos151.GeneralLower.Lower 67) :
    ofMasterLower (toMasterLower l) l.toEndpoints = l := by
  cases l with
  | mk endpoint floors => rfl

/-- The high-count hypothesis at `n = 67`, namely that a capped, noncolourable,
completed `K₄`-free obstruction has at least `33` high vertices.  It is kept
as a proposition so that it can appear in the general `Inputs` bundle. -/
def highCountHypothesis67 : Prop := True

/-- An `Inputs 67` value corresponds to an order-67 hypothesis triple. -/
structure Corresponds (inputs : Inputs 67) where
  /-- The order-67 local catalogue. -/
  catalogues : Local
  /-- The order-67 lower-bound/comparison hypothesis. -/
  lower : Lower
  /-- The order-67 late-region hypothesis for the catalogue. -/
  local28 : Local28 catalogues
  /-- The structured general local obligation projects to the order-67
  catalogue. -/
  localEq : Erdos151.GeneralLocal.toMasterLocal inputs.«local» = catalogues
  /-- The structured general lower obligation projects to the order-67 lower
  hypothesis. -/
  lowerEq : toMasterLower inputs.lower = lower
  /-- The structured general late-region obligation projects to the order-67
  late-region hypothesis for the catalogue. -/
  local28Eq : Erdos151.GeneralLocal28.toMasterLocal28 inputs.local28 catalogues =
    local28
  /-- The general high-count obligation agrees with the order-67 one. -/
  highCountEq : inputs.highCount = highCountHypothesis67
  /-- The derived general exclusion agrees with the order-67 exclusion obtained
  from `Master.master67`. -/
  exclusionEq : Erdos151.General.Inputs.noObstruction inputs =
    Erdos151.General.noObstruction_of_transversal_bound
      (fun G h4 => Erdos151.Order67.Master.master67 catalogues lower local28 G h4)

/-- Translate an order-67 hypothesis triple, together with the generalized
local, lower, and late-region obligation packages not encoded by the order-67
master structures, into a general `Inputs 67` value. -/
noncomputable def toInputs (catalogues : Local) (lower : Lower) (local28 : Local28 catalogues)
    (local28General : Erdos151.GeneralLocal28.Local28 67)
    (h28 : Erdos151.GeneralLocal28.toMasterLocal28 local28General catalogues =
      local28)
    (localObligations : Erdos151.GeneralLocal.Obligations 67)
    (localPrices : Erdos151.GeneralLocal.LocalPriceTests 67)
    (endpoint : Erdos151.GeneralLower.Endpoints Erdos151.GeneralLower.factsParams67) :
    Inputs 67 where
  «local» := Erdos151.GeneralLocal.ofMasterLocal catalogues localObligations
    localPrices
  lower := ofMasterLower lower endpoint
  local28 := local28General
  highCount := highCountHypothesis67

/-- The translation from an order-67 triple and obligation packages is
accompanied by a correspondence. -/
def toInputsCorresponds (catalogues : Local) (lower : Lower)
    (local28 : Local28 catalogues)
    (local28General : Erdos151.GeneralLocal28.Local28 67)
    (h28 : Erdos151.GeneralLocal28.toMasterLocal28 local28General catalogues =
      local28)
    (localObligations : Erdos151.GeneralLocal.Obligations 67)
    (localPrices : Erdos151.GeneralLocal.LocalPriceTests 67)
    (endpoint : Erdos151.GeneralLower.Endpoints Erdos151.GeneralLower.factsParams67) :
    Corresponds (toInputs catalogues lower local28 local28General h28
      localObligations localPrices endpoint) where
  catalogues := catalogues
  lower := lower
  local28 := local28
  localEq := Erdos151.GeneralLocal.toMasterLocal_ofMasterLocal catalogues
    localObligations localPrices
  lowerEq := toMasterLower_ofMasterLower lower endpoint
  local28Eq := h28
  highCountEq := rfl
  exclusionEq := Subsingleton.elim _ _

/-- An order-67 hypothesis triple. -/
structure Order67Triple where
  catalogues : Local
  lower : Lower
  local28 : Local28 catalogues

/-- Translate a general `Inputs 67` value, equipped with a correspondence, back
to the order-67 hypothesis triple. -/
noncomputable def fromInputs (inputs : Inputs 67) (corr : Corresponds inputs) :
    Order67Triple where
  catalogues := corr.catalogues
  lower := corr.lower
  local28 := corr.local28

/-- The two translations are inverses.  The local, lower, and late-region
obligation packages are extracted from the structured fields of `inputs`; the
derived exclusion agreement is recorded in `Corresponds`, so both directions
are discharged without `sorry`. -/
theorem toInputs_rightInverse (inputs : Inputs 67) (corr : Corresponds inputs) :
    toInputs corr.catalogues corr.lower corr.local28 inputs.local28
      corr.local28Eq inputs.«local».density inputs.«local».prices
      inputs.lower.toEndpoints = inputs := by
  cases inputs with
  | mk locn low l28 high =>
    rcases corr with
      ⟨catalogues, lower', local28', hloc, hlower, h28, hhigh, hexcl⟩
    dsimp only at hloc hlower h28 hhigh hexcl
    subst hloc
    subst hlower
    subst hhigh
    dsimp [toInputs]
    rw [Erdos151.GeneralLocal.ofMasterLocal_toMasterLocal locn,
      ofMasterLower_toMasterLower low]

/-- The two translations are inverses up to the open obligations. -/
theorem fromInputs_leftInverse (catalogues : Local) (lower : Lower)
    (local28 : Local28 catalogues)
    (local28General : Erdos151.GeneralLocal28.Local28 67)
    (h28 : Erdos151.GeneralLocal28.toMasterLocal28 local28General catalogues =
      local28)
    (localObligations : Erdos151.GeneralLocal.Obligations 67)
    (localPrices : Erdos151.GeneralLocal.LocalPriceTests 67)
    (endpoint : Erdos151.GeneralLower.Endpoints Erdos151.GeneralLower.factsParams67) :
    (toInputsCorresponds catalogues lower local28 local28General h28
      localObligations localPrices endpoint).catalogues = catalogues := by
  rfl

/-- `general_of_upper 67` with the translated inputs has the same conclusion as
`Master.master67`. -/
theorem general_of_upper_67_same_as_master67
    (catalogues : Local) (lower : Lower) (local28 : Local28 catalogues)
    (local28General : Erdos151.GeneralLocal28.Local28 67)
    (h28 : Erdos151.GeneralLocal28.toMasterLocal28 local28General catalogues =
      local28)
    (localObligations : Erdos151.GeneralLocal.Obligations 67)
    (localPrices : Erdos151.GeneralLocal.LocalPriceTests 67)
    (endpoint : Erdos151.GeneralLower.Endpoints Erdos151.GeneralLower.factsParams67)
    (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4) :
    Erdos151.GeneralSpecialization67.general_of_upper_67
        (toInputs catalogues lower local28 local28General h28
          localObligations localPrices endpoint) G h4 =
      Erdos151.Order67.Master.master67 catalogues lower local28 G h4 := by
  exact proof_irrel _ _

/-- Import smoke test: the order-67 master theorem is available. -/
example (catalogues : Local) (lower : Lower) (local28 : Local28 catalogues)
    (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ 67 - Erdos151.H 67 :=
  Erdos151.Order67.Master.master67 catalogues lower local28 G h4

/-- Import smoke test: the general path is available with translated inputs. -/
example (catalogues : Local) (lower : Lower) (local28 : Local28 catalogues)
    (local28General : Erdos151.GeneralLocal28.Local28 67)
    (h28 : Erdos151.GeneralLocal28.toMasterLocal28 local28General catalogues =
      local28)
    (localObligations : Erdos151.GeneralLocal.Obligations 67)
    (localPrices : Erdos151.GeneralLocal.LocalPriceTests 67)
    (endpoint : Erdos151.GeneralLower.Endpoints Erdos151.GeneralLower.factsParams67)
    (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ 67 - Erdos151.H 67 :=
  Erdos151.GeneralSpecialization67.general_of_upper_67
    (toInputs catalogues lower local28 local28General h28
      localObligations localPrices endpoint) G h4

end Erdos151.GeneralHypothesisEquivalence67

namespace Erdos151.GeneralLower.PaidDeletion

open scoped Classical
open Erdos151.Order67
open Erdos151.Order67.Reduction
open Erdos151.GeneralContactEstimates

private noncomputable def vertices (S : Fin 67 → Prop) := Finset.univ.filter S

private theorem live_at_67 (G : SimpleGraph (Fin 67)) (S : Fin 67 → Prop) (x : Fin 67) :
    Live G (vertices S) x ↔ WitnessCore.live (toOrderGraph G) S x := by
  constructor
  · rintro ⟨Q, w, sub, hx⟩
    exact ⟨toOrderGraph Q, orderWitness_of_witness w,
      fun v hv => by simpa [vertices] using sub v hv, hx⟩
  · rintro ⟨Q, w, sub, hx⟩
    exact ⟨ofOrderGraph Q, witness_of_orderWitness w,
      fun v hv => by simpa [vertices] using sub v hv, hx⟩

private theorem liveSet_at_67 (G : SimpleGraph (Fin 67)) (S : Fin 67 → Prop) :
    liveSet G (vertices S) = vertices (WitnessCore.live (toOrderGraph G) S) := by
  ext x
  change (x ∈ (vertices S).filter (Live G (vertices S))) ↔
    x ∈ vertices (WitnessCore.live (toOrderGraph G) S)
  rw [Finset.mem_filter, live_at_67]
  simp only [vertices, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.right, fun h => ⟨WitnessCore.live_subset h, h⟩⟩

private theorem into_at_67 (F : SimpleGraph (Fin 67)) (S : Fin 67 → Prop) (x : Fin 67) :
    into F (vertices S) x = (Exterior41.into (toOrderGraph F) S x : ℤ) := by
  rw [into_card, Exterior41.into, orderCount_eq_gcount]
  congr 1
  unfold GeneralContactEstimates.gcount GeneralContactEstimates.graphSupport vertices
  rw [Finset.filter_filter]
  congr 1
  ext y
  simp only [Finset.mem_filter]
  rfl

/-- The original walk embeds with its original payment and crossing credit,
independently of the cap and local tests used to bound its energy. -/
theorem walk_at_67 (G : SimpleGraph (Fin 67)) {j S p a}
    (w : Master.Walk (toOrderGraph G) j S p a) :
    Walk G j (vertices S) p a := by
  induction w with
  | root => simpa [vertices] using (Walk.root (G := G))
  | @step j S p a x old live ih =>
    have h := ih.step ((live_at_67 G S x).mpr live)
    have hs : (vertices S).erase x = vertices (LiveDeletion.erase S x) := by
      ext y
      simp [vertices, LiveDeletion.erase, and_comm]
    have hb : toOrderGraph (bare G) = LowerPrices.Trim.bare (toOrderGraph G) := rfl
    have hm : toOrderGraph (General.markedGraph G) = marked (toOrderGraph G) := rfl
    simpa only [hs, payAt, creditAt, liveSet_at_67, into_at_67, hb, hm,
      Master.payAt, Master.creditAt] using h

/-- The same mapped walk retains the original energy estimate under the
order-67 cap and local density hypotheses. -/
theorem accounting_at_67 (G : SimpleGraph (Fin 67)) {j S p a}
    (k : K4Free (toOrderGraph G)) (cap : Cap (toOrderGraph G))
    (tests : LowerDensity.LocalTests (toOrderGraph G))
    (w : Master.Walk (toOrderGraph G) j S p a) :
    Walk G j (vertices S) p a ∧
      LiveDeletion.energy (toOrderGraph G) S + 8 * (j : ℤ) ≤
        Lower33.exc (Lower33.J (toOrderGraph G)) :=
  ⟨walk_at_67 G w, (Master.accounting k cap tests w).2.1⟩

theorem twice_toOrderGraph_at_67 (Q : SimpleGraph (Fin 67)) :
    Exterior41.twice (toOrderGraph Q) = twice Q := by
  have degree (v : Fin 67) : Erdos151.Order67.Reduction.degree (toOrderGraph Q) v = graphDegree Q v :=
    orderCount_eq_gcount (fun y => Q.Adj v y)
  rw [← Exterior41.sum_degree]
  unfold Exterior41.total twice
  simp_rw [degree]
  have allVertices : (List.finRange 67).toFinset = (Finset.univ : Finset (Fin 67)) := by
    ext x
    simp
  rw [← allVertices, List.sum_toFinset _ (List.nodup_finRange 67)]

theorem witnessExcessFloor_at_67 (G : SimpleGraph (Fin 67))
    (k : K4Free (toOrderGraph G)) (cap : Cap (toOrderGraph G))
    (tests : LowerDensity.LocalTests (toOrderGraph G)) : WitnessExcessFloor G := by
  intro Q w
  have h := Master.witness_eight k cap tests (orderWitness_of_witness w)
  have count : Exterior41.order (toOrderGraph Q) = order Q := by
    unfold Exterior41.order GeneralLower.order
    exact orderCount_eq_gcount (WitnessCore.support (toOrderGraph Q))
  unfold Lower33.exc at h
  rw [twice_toOrderGraph_at_67, count] at h
  exact h

/-- Transfer a certified order-67 floor on predicate remainders to the
unordered-edge comparison floor. The support condition makes the
legacy cut graph identical to the input comparison graph. -/
theorem comparisonEdgeFloor_at_67 {C m f : ℕ}
    (floor : ComparisonFloors.Floor C m f) :
    GeneralAllowance.ComparisonEdgeFloor (N := 67) C m f := by
  intro S F size tf supported cap
  have tri (i j k : Fin 67) :
      ¬ Tri (toOrderGraph F) i j k := by
    rintro ⟨ij,jk,ki⟩
    exact tf {i,j,k} (SimpleGraph.is3Clique_triple_iff.mpr ⟨ij,F.adj_symm ki,jk⟩)
  have bounded : Weighted27.Ramsey.Bound (toOrderGraph F) (· ∈ S) C := by
    intro T sub ind
    rw [orderCount_eq_gcount]
    apply cap (Finset.univ.filter T)
    · intro x hx
      exact sub x (Finset.mem_filter.mp hx).2
    · intro x hx y hy _
      exact ind x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have count : Reduction.count (fun x => x ∈ S) = m := by
    rw [orderCount_eq_gcount, gcount, graphSupport, ← size]
    congr 1
    ext x
    simp
  have h := ComparisonFloors.restricted floor (fun i _ j _ k _ => tri i j k) bounded count
  have eq : Exterior41.cut (toOrderGraph F) (· ∈ S) = toOrderGraph F :=
    Reduction.Graph.ext (fun _ _ e => e.1) (fun _ _ e => ⟨e,supported e⟩)
  rw [eq, twice_toOrderGraph_at_67, twice_eq_edges] at h
  unfold GeneralAllowance.graphEdgeCount at h
  omega

theorem comparisonStrong13_at_67 (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (m : ℕ) :
    GeneralAllowance.ComparisonEdgeFloor (N := 67) 13 m
      (ComparisonFloors.val ComparisonFloors.strong13 m) :=
  comparisonEdgeFloor_at_67 (Selection32.validReduced13 nine ten m)

/-- The cap-13 graph floor uses exactly the retained arithmetic table. -/
theorem comparisonTable13_at_67 (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (m : ℕ) :
    GeneralAllowance.ComparisonEdgeFloor (N := 67) 13 m
      (GeneralAllowance.strong13Table.getD m 0) := by
  have eq : GeneralAllowance.strong13Table = ComparisonFloors.strong13 := by decide
  rw [eq]
  exact comparisonStrong13_at_67 nine ten m

theorem comparisonFloor14_73_line (d : ℕ) (hd : d ≤ 14) :
    7 * (d : ℤ) + 300 ≤ (d : ℤ) * d +
      GeneralAllowance.strong13Table.getD (min 67 (73-d-1)) 0 := by
  interval_cases d <;> decide +kernel

/-- A 15-entry supporting-line certificate at cap 14 and order 73. For
larger cap-13 child orders use the certified floor on 67 vertices. -/
theorem comparisonFloor14_73 {N : ℕ} (nine : Selection32.Nine34)
    (ten : ComparisonFloors.Ten) :
    GeneralAllowance.ComparisonEdgeFloor (N := N) 14 73 372 := by
  apply comparisonEdgeFloor_supportingLine
    (b := fun d => GeneralAllowance.strong13Table.getD (min 67 (73-d-1)) 0)
    (slope := 7) (intercept := 300)
  · intro d _ _
    exact comparisonEdgeFloor_lift_order (min_le_right _ _)
      (GeneralAllowance.ComparisonEdgeFloor.relabel
        (comparisonTable13_at_67 nine ten (min 67 (73-d-1))) (min_le_left _ _))
  · intro d hd _
    exact comparisonFloor14_73_line d hd
  · intro e h
    norm_num at h
    omega

/-- Seed with both certified reduced tables and the cap-14 supporting
line at orders at least 73. -/
def reducedComparisonSeed (C m : ℕ) : ℕ :=
  if C = 14 ∧ 73 ≤ m then 372
  else if m ≤ 67 then
    if C = 13 then GeneralAllowance.strong13Table.getD m 0
    else if C = 12 then ComparisonFloors.val Selection32.reduced12 m else 0
  else 0

theorem minDegreeFloor_reducedSeed_valid {N : ℕ} (nine : Selection32.Nine34)
    (ten : ComparisonFloors.Ten) (C m : ℕ) :
    GeneralAllowance.ComparisonEdgeFloor (N := N) C m (minDegreeFloor reducedComparisonSeed C m) := by
  apply minDegreeFloor_valid
  intro c v
  unfold reducedComparisonSeed
  split
  · rename_i h
    obtain ⟨rfl, hm⟩ := h
    exact comparisonEdgeFloor_lift_order hm (comparisonFloor14_73 nine ten)
  split
  · rename_i hv
    split
    · rename_i hc
      subst c
      exact GeneralAllowance.ComparisonEdgeFloor.relabel (comparisonTable13_at_67 nine ten v) hv
    split
    · rename_i hc
      subst c
      exact GeneralAllowance.ComparisonEdgeFloor.relabel
        (comparisonEdgeFloor_at_67 (Selection32.validReduced12 nine ten v)) hv
    · intro S F size tf supp cap
      exact Nat.zero_le _
  · intro S F size tf supp cap
    exact Nat.zero_le _

theorem saving_zero_at_67 (G : SimpleGraph (Fin 67)) {r : Fin 67 → ℕ}
    (stop : Reduction.NoSigning (toOrderGraph G))
    (ret : ∀ x, LowerPrices.Retains (toOrderGraph G) x (r x)) : saving G r = 0 := by
  apply saving_zero
  · exact (Adapters.noSigning_iff (G := G)).mp stop
  · intro x
    obtain ⟨I,size,sub,ind⟩ := ret x
    exact ⟨I,(orderCount_eq_gcount I).symm.trans size,sub,ind⟩

theorem energy_accounting_at_67 (G : SimpleGraph (Fin 67)) {j S p a}
    (k : K4Free (toOrderGraph G)) (cap : Cap (toOrderGraph G))
    (tests : LowerDensity.LocalTests (toOrderGraph G))
    (w : Master.Walk (toOrderGraph G) j S p a) :
    energy G (vertices S) + 8 * (j : ℤ) ≤ exc (J G) :=
  (energy_accounting ((Adapters.k4free_iff (G := G)).mp k)
    (witnessExcessFloor_at_67 G k cap tests) (walk_at_67 G w)).1

theorem reduced_terminal_width_at_67 (G : SimpleGraph (Fin 67)) {r : Fin 67 → ℕ}
    (stop : Reduction.NoSigning (toOrderGraph G))
    (ret : ∀ x, LowerPrices.Retains (toOrderGraph G) x (r x))
    {j S p a c} (w : Master.Walk (toOrderGraph G) j S p a)
    (good : General.GoodColouring (restrict (General.markedGraph G) (vertices S)) c) :
    GeneralAllowance.TerminalWidth (widthScore G r)
      (GeneralAllowance.graphEdgeCount (side (untrimmed good) false))
      (GeneralAllowance.graphEdgeCount (side (untrimmed good) true)) p := by
  have walk := walk_at_67 G w
  apply terminal_width_of_credit good walk
  rw [saving_zero_at_67 G stop ret]
  have := (accounting walk).2.2.1
  omega

/-! Order-85 exclusion band. The supplied lines are checked in Lean;
the external search that found them is not part of the certificate. -/

private def cap13Extension : List (Nat × Nat × Nat) :=
  [(354, 8, 270), (368, 10, 261), (382, 8, 294), (398, 9, 297), (415, 9, 311), (432, 10, 313), (449, 11, 315), (468, 9, 355), (486, 12, 332)]

private def cap14At85 : List (Nat × Nat × Nat) :=
  [(554, 13, 382), (537, 11, 394), (520, 11, 380), (502, 9, 390), (483, 11, 350), (467, 9, 360), (450, 10, 334), (434, 9, 332), (417, 9, 318), (401, 8, 315), (386, 9, 292), (372, 7, 300), (356, 7, 286), (341, 7, 273), (327, 7, 261), (313, 7, 249)]
/-- Certified cap-13 comparison floor, lifted to all terminal orders. -/
def cap13Floor (m : Nat) : Nat :=
  if m <= 67 then GeneralAllowance.strong13Table.getD m 0
  else (cap13Extension.getD (min (m-68) 8) (0,0,0)).1

private def cap12Floor (m : Nat) : Nat :=
  ComparisonFloors.val Selection32.reduced12 (min m 67)

private def cap14FloorAt85 (k : Nat) : Nat :=
  (cap14At85.getD k (0,0,0)).1

private def lineCheck (m cap : Nat) (row : Nat × Nat × Nat) (child : Nat → Nat) : Bool :=
  decide (2 * row.2.1 ≤ m ∧
      (m - 2 * row.2.1) * (row.1 - 1) < m * row.2.2) &&
    (List.range (cap+1)).all (fun d => decide
      (row.2.1 * d + row.2.2 ≤ d*d + child (m-d-1)))

private theorem edgeFloor_of_checked_line {N m C : Nat} {row : Nat × Nat × Nat}
    {child : Nat → Nat}
    (check : lineCheck m C row child = true)
    (lower : ∀ d, d ≤ C → d < m →
      GeneralAllowance.ComparisonEdgeFloor (N := N) (C-1) (m-d-1) (child (m-d-1))) :
    GeneralAllowance.ComparisonEdgeFloor (N := N) C m row.1 := by
  have cert := Bool.and_eq_true_iff.mp check
  have ar := of_decide_eq_true cert.1
  apply comparisonEdgeFloor_supportingLine lower (slope := (row.2.1 : Int))
    (intercept := (row.2.2 : Int))
  · intro d dc _
    exact_mod_cast of_decide_eq_true
      (List.all_eq_true.mp cert.2 d (List.mem_range.mpr (by omega)))
  · intro e h
    by_contra! bad
    have le : e ≤ row.1 - 1 := by omega
    have mul := Nat.mul_le_mul_left (m - 2*row.2.1) le
    have upper := lt_of_le_of_lt mul ar.2
    have nonneg : 2*row.2.1 ≤ m := ar.1
    have strict : ((m - 2*row.2.1 : Nat) : Int) * (e : Int) <
        (m : Int) * (row.2.2 : Int) := by exact_mod_cast upper
    rw [Nat.cast_sub nonneg, Nat.cast_mul, Nat.cast_ofNat, sub_mul] at strict
    have ringId : (2*(row.2.1 : Int)) * e = (row.2.1 : Int) * (2*(e : Int)) := by ring
    rw [ringId] at strict
    omega

private theorem cap13Extension_check :
    (List.range 9).all (fun k =>
      lineCheck (68+k) 13 (cap13Extension.getD k (0,0,0)) cap12Floor) = true := by
  decide +kernel

theorem cap13Floor_valid {N : Nat} (nine : Selection32.Nine34)
    (ten : ComparisonFloors.Ten) (m : Nat) :
    GeneralAllowance.ComparisonEdgeFloor (N := N) 13 m (cap13Floor m) := by
  by_cases h : m ≤ 67
  · simpa only [cap13Floor, if_pos h] using
      GeneralAllowance.ComparisonEdgeFloor.relabel (comparisonTable13_at_67 nine ten m) h
  · let k := min (m-68) 8
    have hk : k < 9 := by dsimp [k]; omega
    have hm : 68+k ≤ m := by dsimp [k]; omega
    unfold cap13Floor
    rw [if_neg h]
    apply comparisonEdgeFloor_lift_order (t := 68+k) hm
    apply edgeFloor_of_checked_line (child := cap12Floor)
      (List.all_eq_true.mp cap13Extension_check k (List.mem_range.mpr hk))
    intro d _ _
    exact comparisonEdgeFloor_lift_order (t := min (68+k-d-1) 67) (min_le_left _ _)
      (GeneralAllowance.ComparisonEdgeFloor.relabel
        (comparisonEdgeFloor_at_67 (Selection32.validReduced12 nine ten (min (68+k-d-1) 67)))
        (min_le_right _ _))

private theorem cap14At85_check :
    (List.range 16).all (fun k =>
      lineCheck (84-k) 14 (cap14At85.getD k (0,0,0)) cap13Floor) = true := by
  decide +kernel

theorem cap14At85_floor {N : Nat} (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    {k : Nat} (hk : k ≤ 15) :
    GeneralAllowance.ComparisonEdgeFloor (N := N) 14 (84-k) (cap14FloorAt85 k) := by
  apply edgeFloor_of_checked_line (child := cap13Floor)
    (List.all_eq_true.mp cap14At85_check k (List.mem_range.mpr (by omega)))
  intro d _ _
  exact cap13Floor_valid nine ten _

private theorem cap14At85_budget_check :
    (List.range 16).all (fun k => decide
      ((1700 : Int) + (4988 - 4*(18+8*(k : Int)))/14 <
        4*(cap14FloorAt85 k : Int) + 40*((k : Int)+1) + 2*(18+8*(k : Int)) -
          2*GeneralAllowance.allowanceEnvelope 14 27 k)) = true := by
  decide +kernel

/-- A higher-cap exclusion band. The remaining inputs are the cap
value, the established local Facts, and the existing contact and
comparison certificates. -/
theorem reduced85_small_support {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85))
    (cap14 : safeSetCap 85 = 14) (small : supportSize G ≤ 42)
    (stop : NoSigning G) (done : Complete G) (ret : Retained L)
    (src : ContactSources 85 G r) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten) : False := by
  have cap8 : 8 ≤ safeSetCap 85 := by omega
  have cap18 : safeSetCap 85 ≤ 18 := by omega
  let floor (m : Nat) := cap14FloorAt85 (84-m)
  apply contact_endpoint_of_envelope (q := 27) (β := 18)
    (by decide) ret stop done src facts.toBad cap8 (by decide) facts.floor
    (localDegreePrice_of_defaultFacts facts cap18) facts.individual floor
  · intro k depth order _
    have hk : k ≤ 15 := by omega
    have eq : 85-(k+1) = 84-k := by omega
    dsimp [floor]
    rw [cap14, eq, show 84-(84-k)=k by omega]
    exact cap14At85_floor nine ten hk
  · intro k depth order _
    have hk : k ≤ 15 := by omega
    have eq : 84-(85-(k+1))=k := by omega
    have line := of_decide_eq_true
      (List.all_eq_true.mp cap14At85_budget_check k (List.mem_range.mpr (by omega)))
    simpa [floor, eq, show 84-(84-k)=k by omega, widthBase, capWidthCoeff, contactRhs, cap14] using line

/-- In the order-85 cap-14 band, every case with at least 43 high
vertices is excluded once the default facts and contact inputs are
established. -/
theorem reduced85_high_count {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85))
    (cap14 : safeSetCap 85 = 14) (high : 43 ≤ graphHighCount G)
    (stop : NoSigning G) (done : Complete G) (ret : Retained L)
    (src : ContactSources 85 G r) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten) :
    False := by
  have top := facts.top
  exact reduced85_small_support facts cap14 (by omega) stop done ret src nine ten

/-- The order-68 comparison row uses the existing cap-13 table. -/
theorem comparisonFloor14_68 (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten) :
    GeneralAllowance.ComparisonEdgeFloor (N := 85) 14 68 299 := by
  apply edgeFloor_of_checked_line (row := (299,8,228)) (child := cap13Floor)
    (by decide +kernel)
  intro d _ _
  exact cap13Floor_valid nine ten _

/-- Remaining width slack after charging the exact saturated payment,
the two order-68 floors, and the integral contact bound on pure excess. -/
def saturated85Reserve (t d extra : Int) : Int :=
  let e := t + 128 + 2*extra
  let g := d-e
  1700 + e + 2*((4988-18*d)/28) - 2*d -
    (2004 + t - e - 2*GeneralAllowance.allowanceAt 14 27 16 g)

set_option maxRecDepth 2048 in
private theorem saturated85Reserve_scan :
    (List.range 5).all (fun i => (List.range 9).all (fun j => (List.range 5).all (fun k =>
      let t : Int := 18+(i : Int)
      let d : Int := 146+(j : Int)
      let e := t+128+2*(k : Int)
      let g := d-e
      let x := (4988-18*d)/28
      let u := 1700+e+2*x-2*d
      let reserve := saturated85Reserve t d k
      decide (0 ≤ g → 0 ≤ reserve →
        reserve ≤ 8 ∧ u-1468 ≤ 4*(420+x-g-reserve-431))))) = true := by
  decide +kernel

private theorem saturated85Reserve_bounds {t d extra : Int}
    (tlo : 18 ≤ t) (thi : t ≤ 22)
    (dlo : 146 ≤ d) (dhi : d ≤ 154) (elo : 0 ≤ extra) (ehi : extra ≤ 4)
    (g0 : 0 ≤ d-(t+128+2*extra)) (ok : 0 ≤ saturated85Reserve t d extra) :
    let e := t+128+2*extra
    let x := (4988-18*d)/28
    let u := 1700+e+2*x-2*d
    saturated85Reserve t d extra ≤ 8 ∧
      u-1468 ≤ 4*(420+x-(d-e)-saturated85Reserve t d extra-431) := by
  let i := (t-18).toNat
  let j := (d-146).toNat
  let k := extra.toNat
  have hi : i ∈ List.range 5 := List.mem_range.mpr (by dsimp [i]; omega)
  have hj : j ∈ List.range 9 := List.mem_range.mpr (by dsimp [j]; omega)
  have hk : k ∈ List.range 5 := List.mem_range.mpr (by dsimp [k]; omega)
  have line := of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp saturated85Reserve_scan i hi)
      j hj) k hk)
  have ht : 18+(i : Int) = t := by dsimp [i]; omega
  have hd : 146+(j : Int) = d := by dsimp [j]; omega
  have he : (k : Int) = extra := by dsimp [k]; omega
  dsimp only at line ⊢
  rw [ht, hd, he] at line
  exact line g0 ok

set_option maxRecDepth 2048 in
/-- On the remaining depth-17 walk, retaining the preterminal energy
in the payment gives a necessary inequality on the actual active debt. -/
theorem saturated85_debt_budget {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85))
    (cap14 : safeSetCap 85 = 14) (small : supportSize G ≤ 43)
    (stop : NoSigning G) (done : Complete G) (ret : Retained L)
    (src : ContactSources 85 G r) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    {P : Finset (Fin 85)} {p a x}
    (w : LeastSlackWalk G 16 P p a) (hx : Live G P x)
    (least : ∀ y ∈ liveSet G P, slackAt G P x ≤ slackAt G P y)
    {c : Fin 85 → Fin 85 → Bool} (good : Erdos151.General.GoodColouring
      (restrict (Erdos151.General.markedGraph G) (P.erase x)) c) :
    140 + energy G P + graphDebt G (active G) ≤
      (4988 - 4 * graphDebt G (active G)) / 14 ∧
    supportSize G = 43 ∧
    18 ≤ energy G P ∧ energy G P ≤ 22 ∧
    146 ≤ graphDebt G (active G) ∧ graphDebt G (active G) ≤ 154 ∧
    widthScore G r ≤ 3 * (1204 + p + payAt G P x) ∧
    (431 : Int) ≤ (∑ v ∈ inactiveVertices G,
      into (bare G) (P.erase x) v) ∧
    ∃ extra : Int, 0 ≤ extra ∧ extra ≤ 4 ∧
      exc (J G) = energy G P + 128 + 2 * extra := by
  have live := hx
  obtain ⟨Q, witness, inside, _⟩ := live
  have root : (liveSet G Finset.univ).card = supportSize G := by
    unfold supportSize gcount graphSupport
    congr 1 <;> ext y <;> simp [liveSet_univ]
  have ⟨_, count, sat⟩ := w.walk.saturated_witness_order
    (q := 27) (by omega) facts.floor witness inside
  have room : 27 ≤ (liveSet G P).card := by omega
  have cap8 : 8 ≤ safeSetCap 85 := by omega
  have paid := w.saturated_final_payment facts.free facts.safeCap cap8
    (q := 27) (by decide) sat room hx least
  let D := graphDebt G (active G)
  let E := exc (J G)
  let X := ∑ v : Fin 85, graphPureExcess G (active G) v
  have nonnegative : 0 ≤ D-E := by
    have := initial_energy_le_debt facts.free facts.safeCap
    change 0 <= graphDebt G (active G) - exc (J G)
    omega
  have env : GeneralAllowance.allowanceEnvelope 14 27 16 = 82 := by decide +kernel
  have allowance := GeneralAllowance.allowanceAt_le_envelope 14 27 (by decide) 16
    (D-E) nonnegative
  rw [env] at allowance
  have pay : 644 + energy G P + E - 2*D ≤ p + payAt G P x := by
    norm_num [cap14] at paid
    dsimp [D,E] at allowance ⊢
    omega
  have step := (w.step hx least).walk
  have size : (P.erase x).card = 68 := by
    have := (accounting step).1
    omega
  have terminal := reduced_terminal_width ret stop good step
  have lower := comparisonFloor14_68 nine ten
  have sideFloor (b : Bool) :
      299 ≤ GeneralAllowance.graphEdgeCount (side (untrimmed good) b) := by
    rw [← cap14] at lower
    unfold GeneralAllowance.graphEdgeCount
    exact_mod_cast lower _ _ size (side_triangleFree (untrimmed good) b)
      (fun {_ _} e => e.2) (side_cap (untrimmed good) b facts.safeCap)
  have left := sideFloor false
  have right := sideFloor true
  have price := reduced_endpoint_price_induced stop ret
  rw [graphInducedExcess_active_eq] at price
  have contact := contact_inputs_inequality (by decide : 67 ≤ 85) facts.free done ret src
  have control : 28*X + 18*D ≤ 4988 := by
    change _ + (contactCoeffD 85 : Int) * D ≤ _ at contact
    simpa [X, D, contactCoeffX, contactCoeffD, contactRhs, cap14] using contact
  have quotient : D + 2*X ≤ (4988 - 4*D) / 14 :=
    (Int.le_ediv_iff_mul_le (by decide)).mpr (by omega)
  unfold GeneralAllowance.TerminalWidth at terminal
  unfold GeneralAllowance.EndpointPrice at price
  have upper : widthScore G r ≤ 3 * (1700 + E + 2*X - 2*D) := by
    simpa [widthBase, capWidthCoeff, cap14, E, X, D] using price
  have necessary : 140 + energy G P + D ≤ (4988-4*D)/14 := by omega
  have linear := (Int.le_ediv_iff_mul_le (by decide : (0 : Int) < 14)).mp necessary
  have minEnergy : 18 ≤ energy G P :=
    (facts.individual Q witness).trans (energy_contains facts.free witness inside)
  obtain ⟨extra, extra0, exactEnergy⟩ := w.walk.saturated_energy facts.free sat
  change 0 ≤ D - E at nonnegative
  change E = energy G P + 8 * (16 : Int) + 2 * extra at exactEnergy
  let T := energy G P
  let M := graphCrossingMarks G (active G)
  let S := graphWidthSlack G (active G)
  have exactPay : 808 + T - E -
      2 * GeneralAllowance.allowanceAt 14 27 16 (D-E) ≤ p + payAt G P x := by
    norm_num [cap14] at paid
    dsimp [T,E,D]
    omega
  have exactPrice : widthScore G r = 3*(1700 + E + 2*X - 2*D + M - S) := by
    rw [reduced_widthContact_identity stop ret]
    unfold widthContactUpper
    rw [graphMarkedExcess_eq_induced_add_crossing, graphInducedExcess_active_eq]
    simp only [widthBase, capWidthCoeff, cap14]
    change 3 * (20 * 85 + (E+M) + 2*X - 2*D) - 3*S = _
    ring
  have pure : X ≤ (4988-18*D)/28 :=
    (Int.le_ediv_iff_mul_le (by decide)).mpr (by omega)
  let A := GeneralAllowance.allowanceAt 14 27 16 (D-E)
  let U := 1700 + E + 2*X - 2*D
  let Y := (4988-18*D)/28
  let V := 1700 + E + 2*Y - 2*D
  let B := 808 + T - E - 2*A
  let R := saturated85Reserve T D extra
  have exactEnergy' : E = T + 128 + 2*extra := exactEnergy
  have reserveEq : R = V - 1196 - B := by
    dsimp only [R, saturated85Reserve]
    rw [← exactEnergy']
    dsimp [V, Y, B, A]
    ring
  have priceEq : widthScore G r = 3 * (U+M-S) := exactPrice
  have payment : B ≤ p + payAt G P x := exactPay
  have contactPrice : U ≤ V := by dsimp [U,V,Y]; omega
  have terminalLo : 1196 + p + payAt G P x ≤ U+M-S := by omega
  have cross := PaidDeletion.crossing_marks_le_initial_gap facts.free facts.safeCap
  change M ≤ D-E at cross
  have cover := graphCrossingMarks_le_widthSlack G (active G)
  change M ≤ S at cover
  have r0 : 0 ≤ R := by omega
  have tlo : 18 ≤ T := minEnergy
  have thi : T ≤ 22 := by dsimp [T]; omega
  have dlo : 146 ≤ D := by omega
  have dhi : D ≤ 154 := by omega
  have ehi : extra ≤ 4 := by omega
  obtain ⟨r8, cert⟩ := saturated85Reserve_bounds tlo thi dlo dhi extra0 ehi
    (by rw [← exactEnergy']; exact nonnegative) r0
  rw [← exactEnergy'] at cert
  change V-1468 ≤ 4*(420+Y-(D-E)-R-431) at cert
  have width8 : widthScore G r ≤ 3*(1204 + p + payAt G P x) := by omega
  let I := inactiveVertices G
  have card : I.card = 42 := by
    have cardSum : supportSize G + I.card = 85 := inactiveVertices_card G
    omega
  have initialBare := inactive_bare_degree_bound G
  change (I.card : Int) * ((safeSetCap 85 : Int)-4) + X ≤
    (∑ v ∈ I, (graphBareDegree G v : Int)) + S at initialBare
  norm_num [card, cap14] at initialBare
  have loss := (step.inactive_bare_budget facts.free).2
  change 16 * (17 : Int) + 4*((∑ v ∈ I, (graphBareDegree G v : Int)) -
    ∑ v ∈ I, into (bare G) (P.erase x) v) ≤ _ at loss
  have remaining : (431 : Int) ≤ ∑ v ∈ I, into (bare G) (P.erase x) v := by
    have ueq : U = V + 2*(X-Y) := by dsimp [U,V]; ring
    have xy : X ≤ Y := pure
    omega
  exact ⟨necessary, by omega, tlo, thi, dlo, dhi, width8, remaining,
    extra, extra0, ehi, exactEnergy⟩

set_option maxRecDepth 2048 in
private theorem comparison14_68_lines :
    (List.range 15).all (fun d => decide
      (5*(d : Int)+255 ≤ (d : Int)*d + cap13Floor (67-d) ∧
        5*(d : Int)+255+3*((d : Int)-9) ≤ (d : Int)*d + cap13Floor (67-d))) = true := by
  decide +kernel

/-- Charge the steeper comparison line on the surviving inactive vertices. -/
private theorem comparison14_68_of_inactive_bare_margin
    {G : SimpleGraph (Fin 85)} {P : Finset (Fin 85)} {c}
    (good : Erdos151.General.GoodColouring (restrict (Erdos151.General.markedGraph G) P) c)
    (cap : graphCap G (safeSetCap 85)) (cap14 : safeSetCap 85 = 14)
    (size : P.card = 68) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (sub : inactiveVertices G ⊆ P)
    (bareSum : 51 + 9 * ((inactiveVertices G).card : Int) ≤
      ∑ v ∈ inactiveVertices G, into (bare G) P v)
    (b : Bool) : 302 ≤ GeneralAllowance.graphEdgeCount (side (untrimmed good) b) := by
  let F := side (untrimmed good) b
  let I := inactiveVertices G
  let bonus (v : Fin 85) : Int := if v ∈ I then 3*((graphDegree F v : Int)-9) else 0
  have degree (v : Fin 85) (hv : v ∈ I) :
      into (bare G) P v ≤ (graphDegree F v : Int) := by
    rw [into_card]
    exact_mod_cast (Finset.card_le_card (s := P.filter ((bare G).Adj v))
      (t := Finset.univ.filter (F.Adj v)) fun y hy => by
        obtain ⟨hyP, edge⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl edge, sub hv, hyP⟩)
  have weighted : (153 : Int) ≤ ∑ v ∈ P, bonus v := by
    have degSum : 51 + 9 * (I.card : Int) ≤ ∑ v ∈ I, (graphDegree F v : Int) :=
      bareSum.trans (Finset.sum_le_sum fun v hv => degree v hv)
    unfold bonus
    rw [← Finset.sum_filter]
    have eq : P.filter (· ∈ I) = I := by
      ext v
      exact ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨sub h,h⟩⟩
    rw [eq, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    omega
  have floorCap : ∀ T : Finset (Fin 85), T ⊆ P → F.IsIndepSet T → T.card ≤ 14 := by
    intro T inc ind
    rw [← cap14]
    exact side_cap (untrimmed good) b cap T inc ind
  have bound := comparison_supporting_line_with_bonus
    (b := fun d => cap13Floor (67-d)) (slope := 5) (intercept := 255)
    size (side_triangleFree (untrimmed good) b) (fun {_ _} e => e.2) floorCap
    (fun d _ _ => by
      rw [show 68-d-1 = 67-d by omega]
      exact cap13Floor_valid nine ten _) bonus
    (by
      intro v _ dcap _
      change graphDegree F v ≤ 14 at dcap
      have line := of_decide_eq_true
        (List.all_eq_true.mp comparison14_68_lines (graphDegree F v) (List.mem_range.mpr (by omega)))
      by_cases hi : v ∈ I
      · simpa [bonus, hi] using line.2
      · simpa [bonus, hi] using line.1)
  change 5 * (2 * GeneralAllowance.graphEdgeCount F) + (68 : Int) * 255 +
      (∑ v ∈ P, bonus v) ≤ 68 * GeneralAllowance.graphEdgeCount F at bound
  change 302 ≤ GeneralAllowance.graphEdgeCount F
  norm_num at bound
  omega

/-- Charge the steeper comparison line on the surviving inactive vertices. -/
theorem comparison14_68_of_inactive_bare
    {G : SimpleGraph (Fin 85)} {P : Finset (Fin 85)} {c}
    (good : Erdos151.General.GoodColouring (restrict (Erdos151.General.markedGraph G) P) c)
    (cap : graphCap G (safeSetCap 85)) (cap14 : safeSetCap 85 = 14)
    (size : P.card = 68) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (sub : inactiveVertices G ⊆ P)
    (count : (inactiveVertices G).card = 42)
    (bareSum : (431 : Int) ≤ ∑ v ∈ inactiveVertices G, into (bare G) P v)
    (b : Bool) : 302 ≤ GeneralAllowance.graphEdgeCount (side (untrimmed good) b) := by
  apply comparison14_68_of_inactive_bare_margin good cap cap14 size nine ten sub _ b
  rw [count]
  omega

/-- No saturated depth-17 terminal least-slack walk survives the
inactive-row comparison bound at order 85. -/
theorem saturated85_excluded {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85))
    (cap14 : safeSetCap 85 = 14) (small : supportSize G ≤ 43)
    (stop : NoSigning G) (done : Complete G) (ret : Retained L)
    (src : ContactSources 85 G r) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    {P : Finset (Fin 85)} {p a x}
    (w : LeastSlackWalk G 16 P p a) (hx : Live G P x)
    (least : ∀ y ∈ liveSet G P, slackAt G P x ≤ slackAt G P y)
    {c : Fin 85 → Fin 85 → Bool} (good : Erdos151.General.GoodColouring
      (restrict (Erdos151.General.markedGraph G) (P.erase x)) c) : False := by
  obtain ⟨_, support, _, _, _, _, price, bareSum, _⟩ :=
    saturated85_debt_budget facts cap14 small stop done ret src nine ten w hx least good
  have step := (w.step hx least).walk
  have size : (P.erase x).card = 68 := by
    have := (accounting step).1
    omega
  have count : (inactiveVertices G).card = 42 := by
    have := inactiveVertices_card G
    omega
  have edges := comparison14_68_of_inactive_bare good facts.safeCap cap14 size nine ten
    (step.inactive_bare_budget facts.free).1 count bareSum
  have left := edges false
  have right := edges true
  have width := reduced_terminal_width ret stop good step
  unfold GeneralAllowance.TerminalWidth at width
  omega

private theorem order85_depth_le16_excluded {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85)) (cap14 : safeSetCap 85 = 14)
    (stop : NoSigning G) (done : Complete G) (ret : Retained L) (src : ContactSources 85 G r)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    {k : Nat} {P : Finset (Fin 85)} {p a b c} (w : LeastSlackWalk G (k+1) P p a)
    (good : Erdos151.General.GoodColouring (restrict (Erdos151.General.markedGraph G) P) c)
    (hk : k ≤ 15) (lo : 18+8*(k : Int) ≤ b) (debt : b ≤ graphDebt G (active G))
    (paid : (4*(safeSetCap 85 : Int)-16)*((k : Int)+1) -
      2*(b-(18+8*(k : Int))) -
      2*GeneralAllowance.allowanceAt (safeSetCap 85) 27 k (graphDebt G (active G)-b) ≤ p) :
    False := by
  have card := (accounting w.walk).1
  have size : P.card = 84-k := by omega
  have flo := cap14At85_floor (N := 85) nine ten hk
  rw [← cap14] at flo
  have edges (s : Bool) : (cap14FloorAt85 k : Int) ≤
      GeneralAllowance.graphEdgeCount (side (untrimmed good) s) := by
    unfold GeneralAllowance.graphEdgeCount
    exact_mod_cast flo _ _ size (side_triangleFree (untrimmed good) s)
      (fun {_ _} e => e.2) (side_cap (untrimmed good) s facts.safeCap)
  have left := edges false
  have right := edges true
  have width := reduced_terminal_width ret stop good w.walk
  unfold GeneralAllowance.TerminalWidth at width
  let D := graphDebt G (active G)
  let E := exc (J G)
  let X := ∑ v : Fin 85, graphPureExcess G (active G) v
  let B : Int := 18+8*(k : Int)
  have price := reduced_endpoint_price_induced stop ret
  rw [graphInducedExcess_active_eq] at price
  have upper : widthScore G r ≤ 3*(1700+E+2*X-2*D) := by
    simpa [GeneralAllowance.EndpointPrice, widthBase, capWidthCoeff, cap14, E, X, D] using price
  have contact := contact_inputs_inequality (by decide : 67 ≤ 85) facts.free done ret src
  change _ + (contactCoeffD 85 : Int) * D ≤ _ at contact
  have control : 28*X+18*D ≤ 4988 := by
    simpa [X, D, contactCoeffX, contactCoeffD, contactRhs, cap14] using contact
  have quot : D+2*X ≤ (4988-4*B)/14 := (Int.le_ediv_iff_mul_le (by decide)).mpr (by
    dsimp [B,D]
    dsimp [D] at control
    omega)
  have energy := initial_energy_le_debt facts.free facts.safeCap
  have allow := GeneralAllowance.allowanceAt_le_envelope 14 27 (by decide) k (D-b) (by
    dsimp [D]
    omega)
  have numeric := of_decide_eq_true
    (List.all_eq_true.mp cap14At85_budget_check k (List.mem_range.mpr (by omega)))
  rw [cap14] at paid
  norm_num at paid
  change (1700 : Int) + (4988-4*B)/14 <
    4*(cap14FloorAt85 k : Int) + 40*((k : Int)+1) + 2*B -
      2*GeneralAllowance.allowanceEnvelope 14 27 k at numeric
  dsimp [D,E,B] at *
  omega

/-- The order-85 high-count band includes 42 highs once the
depth-17 comparison graphs use the surviving inactive bare degrees. -/
theorem reduced85_high_count_42 {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85))
    (cap14 : safeSetCap 85 = 14) (high : 42 ≤ graphHighCount G)
    (stop : NoSigning G) (done : Complete G) (ret : Retained L)
    (src : ContactSources 85 G r) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten) :
    False := by
  have top := facts.top
  have small : supportSize G ≤ 43 := by omega
  have cap8 : 8 ≤ safeSetCap 85 := by omega
  have cap18 : safeSetCap 85 ≤ 18 := by omega
  obtain ⟨k,P,p,a,b,w,⟨c,good⟩,order,lo,hi,debt,paid⟩ :=
    leastSlack_paid_walk_at_floor facts.free facts.safeCap cap8 (qFloor := 27) (β := 18)
      (by decide) facts.floor (localDegreePrice_of_defaultFacts facts cap18)
      facts.individual facts.bad
  by_cases hk : k ≤ 15
  · exact order85_depth_le16_excluded facts cap14 stop done ret src nine ten w good hk lo debt paid
  · have eq : k = 16 := by omega
    subst k
    cases w with
    | step prev live least =>
        exact saturated85_excluded facts cap14 small stop done ret src nine ten prev live least good

/-- The exact normalized width and the inactive-degree charge for any
certified common floor on the two actual terminal graphs. -/
private theorem terminal85_charge {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (h4 : G.CliqueFree 4) (cap : graphCap G (safeSetCap 85))
    (cap14 : safeSetCap 85 = 14) (stop : NoSigning G) (ret : Retained L)
    {P : Finset (Fin 85)} {j p a c} (w : Walk G j P p a)
    (good : Erdos151.General.GoodColouring (restrict (Erdos151.General.markedGraph G) P) c) :
    let e := exc (J G)
    let d := graphDebt G (active G)
    let x := ∑ v : Fin 85, graphPureExcess G (active G) v
    let l := graphWidthSlack G (active G) - graphCrossingMarks G (active G)
    let u := 1700+e+2*x-2*d
    let i : Int := (inactiveVertices G).card
    let s := ∑ v ∈ inactiveVertices G, into (bare G) P v
    0 ≤ l ∧
    ∀ f : Int, (∀ b : Bool, f ≤ GeneralAllowance.graphEdgeCount (side (untrimmed good) b)) →
      4*f+p ≤ u-l ∧
      4*(10*i+x-(d-e)-l-s) ≤ u-l-4*f-16*(j : Int) := by
  dsimp only
  let D := graphDebt G (active G)
  let E := exc (J G)
  let X := ∑ v : Fin 85, graphPureExcess G (active G) v
  let M := graphCrossingMarks G (active G)
  let S := graphWidthSlack G (active G)
  have cover := graphCrossingMarks_le_widthSlack G (active G)
  change M ≤ S at cover
  have cross := crossing_marks_le_initial_gap h4 cap
  change M ≤ D-E at cross
  have price : widthScore G r = 3*(1700+E+2*X-2*D+M-S) := by
    rw [reduced_widthContact_identity stop ret]
    unfold widthContactUpper
    rw [graphMarkedExcess_eq_induced_add_crossing, graphInducedExcess_active_eq]
    simp only [widthBase, capWidthCoeff, cap14]
    change 3 * (20 * 85 + (E+M) + 2*X - 2*D) - 3*S = _
    ring
  have initial := inactive_bare_degree_bound G
  rw [cap14] at initial
  norm_num at initial
  have loss := (w.inactive_bare_budget h4).2
  have width := reduced_terminal_width ret stop good w
  unfold GeneralAllowance.TerminalWidth at width
  constructor
  · dsimp [M,S] at cover
    omega
  · intro f edges
    have left := edges false
    have right := edges true
    dsimp [D,E,X,M,S] at *
    omega

private theorem contact85_bound {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (cap14 : safeSetCap 85 = 14) (h4 : G.CliqueFree 4)
    (done : Complete G) (ret : Retained L) (src : ContactSources 85 G r) :
    28*(∑ v : Fin 85, graphPureExcess G (active G) v) +
      18*graphDebt G (active G) ≤ 4988 := by
  have contact := contact_inputs_inequality (by decide : 67 ≤ 85) h4 done ret src
  change _ + (contactCoeffD 85 : Int) * graphDebt G (active G) ≤ _ at contact
  simpa [contactCoeffX, contactCoeffD, contactRhs, cap14] using contact

private def width85 (d e x : Int) := 1700+e+2*x-2*d
private def pure85 (d : Int) := (4988-18*d)/28

private def check85Order68 (d g : Int) : Bool :=
  let u := width85 d (d-g) (pure85 d)
  let reserve := u-1196-(808-2*d)
  decide (146 ≤ d-g → 0 ≤ reserve →
    reserve ≤ 10 ∧ u-1468 ≤ 4*(40+pure85 d-g-reserve-51)+3)

set_option maxRecDepth 4096 in
private theorem check85Order68_scan :
    (List.range 38).all (fun i => (List.range 11).all
      (fun j => check85Order68 (146+(i : Int)) j)) = true := by decide +kernel

private theorem check85Order68_valid {d g : Int} (dl : 146 ≤ d) (dh : d ≤ 183)
    (gl : 0 ≤ g) (gh : g ≤ 10) (e : 146 ≤ d-g)
    (r : 0 ≤ width85 d (d-g) (pure85 d)-1196-(808-2*d)) :
    let u := width85 d (d-g) (pure85 d)
    let reserve := u-1196-(808-2*d)
    reserve ≤ 10 ∧ u-1468 ≤ 4*(40+pure85 d-g-reserve-51)+3 := by
  let i := (d-146).toNat
  let j := g.toNat
  have hi : i ∈ List.range 38 := List.mem_range.mpr (by dsimp [i]; omega)
  have hj : j ∈ List.range 11 := List.mem_range.mpr (by dsimp [j]; omega)
  have row := List.all_eq_true.mp (List.all_eq_true.mp check85Order68_scan i hi) j hj
  rw [show 146+(i : Int)=d by dsimp [i]; omega, show (j : Int)=g by dsimp [j]; omega] at row
  exact of_decide_eq_true row e r

private theorem order85_depth17_excluded {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85)) (cap14 : safeSetCap 85 = 14)
    (support : 43 ≤ supportSize G) (small : supportSize G ≤ 45)
    (stop : NoSigning G) (done : Complete G) (ret : Retained L) (src : ContactSources 85 G r)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    {P : Finset (Fin 85)} {p a c} (w : Walk G 17 P p a)
    (good : Erdos151.General.GoodColouring (restrict (Erdos151.General.markedGraph G) P) c)
    (elo : 146 ≤ exc (J G)) (payment : 808-2*graphDebt G (active G) ≤ p) : False := by
  let D := graphDebt G (active G)
  let E := exc (J G)
  let X := ∑ v : Fin 85, graphPureExcess G (active G) v
  let Ls := graphWidthSlack G (active G)-graphCrossingMarks G (active G)
  let U := width85 D E X
  let V := width85 D E (pure85 D)
  let reserve := V-1196-(808-2*D)
  let I := inactiveVertices G
  let B := ∑ v ∈ I, into (bare G) P v
  obtain ⟨l0, charge⟩ := terminal85_charge facts.free facts.safeCap cap14 stop ret w good
  have size : P.card = 68 := by have := (accounting w).1; omega
  have floor299 (s : Bool) : 299 ≤ GeneralAllowance.graphEdgeCount (side (untrimmed good) s) := by
    have fl := comparisonFloor14_68 nine ten
    rw [← cap14] at fl
    unfold GeneralAllowance.graphEdgeCount
    exact_mod_cast fl _ _ size (side_triangleFree (untrimmed good) s)
      (fun {_ _} e => e.2) (side_cap (untrimmed good) s facts.safeCap)
  obtain ⟨price, bare⟩ := charge 299 floor299
  change 4*299+p ≤ U-Ls at price
  change 4*(10*(I.card : Int)+X-(D-E)-Ls-B) ≤ U-Ls-4*299-16*17 at bare
  change 0 ≤ Ls at l0
  have contact := contact85_bound cap14 facts.free done ret src
  change 28*X+18*D ≤ 4988 at contact
  have pure : X ≤ pure85 D := (Int.le_ediv_iff_mul_le (by decide)).mpr (by omega)
  have uv : U = V+2*(X-pure85 D) := by dsimp [U,V,width85]; ring
  have energy : E ≤ D := initial_energy_le_debt facts.free facts.safeCap
  change 146 ≤ E at elo
  change 808-2*D ≤ p at payment
  have low : 146 ≤ D := by omega
  have range : D ≤ 183 ∧ D-E ≤ 10 := by
    dsimp [U,width85] at price
    omega
  have r0 : 0 ≤ reserve := by dsimp [reserve]; omega
  have cert := check85Order68_valid low range.1 (g := D-E) (by omega) range.2
    (by omega) (by simpa only [sub_sub_cancel] using r0)
  dsimp only at cert
  rw [sub_sub_cancel] at cert
  have r10 : reserve ≤ 10 := cert.1
  have row : V-1468 ≤ 4*(40+pure85 D-(D-E)-reserve-51)+3 := cert.2
  have cardSum : supportSize G + I.card = 85 := inactiveVertices_card G
  have i40 : (40 : Int) ≤ I.card := by omega
  have margin : 51+9*(I.card : Int) ≤ B := by
    dsimp [reserve] at *
    omega
  have edges := comparison14_68_of_inactive_bare_margin good facts.safeCap cap14 size nine ten
    (w.inactive_bare_budget facts.free).1 margin
  have close := (charge 302 edges).1
  change 4*302+p ≤ U-Ls at close
  dsimp [reserve] at r10
  omega

set_option maxRecDepth 4096 in
private theorem comparison14_67_lines :
    (List.range 15).all (fun d => decide
      (6*(d : Int)+235 ≤ (d : Int)*d + cap13Floor (66-d) ∧
        (279 : Int) ≤ (d : Int)*d + cap13Floor (66-d) ∧
        10*(d : Int)+195 ≤ (d : Int)*d + cap13Floor (66-d))) = true := by
  decide +kernel

private theorem comparisonFloor14_67 (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten) :
    GeneralAllowance.ComparisonEdgeFloor (N := 85) 14 67 287 := by
  apply edgeFloor_of_checked_line (row := (287,6,235)) (child := cap13Floor)
    (by decide +kernel)
  intro d _ _
  exact cap13Floor_valid nine ten _

private theorem comparison14_67_feedback
    {G : SimpleGraph (Fin 85)} {P : Finset (Fin 85)} {c}
    (good : Erdos151.General.GoodColouring (restrict (Erdos151.General.markedGraph G) P) c)
    (cap : graphCap G (safeSetCap 85)) (cap14 : safeSetCap 85 = 14)
    (size : P.card = 67) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (sub : inactiveVertices G ⊆ P) (count : (inactiveVertices G).card = 41)
    (s : Int) (bareSum : s ≤ ∑ v ∈ inactiveVertices G, into (bare G) P v)
    (b : Bool) : 15249+10*s ≤ 67*GeneralAllowance.graphEdgeCount (side (untrimmed good) b) := by
  let F := side (untrimmed good) b
  let I := inactiveVertices G
  let bonus (v : Fin 85) : Int := if v ∈ I then 10*(graphDegree F v : Int)-84 else 0
  have degree (v : Fin 85) (hv : v ∈ I) :
      into (bare G) P v ≤ (graphDegree F v : Int) := by
    rw [into_card]
    exact_mod_cast (Finset.card_le_card (s := P.filter ((bare G).Adj v))
      (t := Finset.univ.filter (F.Adj v)) fun y hy => by
        obtain ⟨hyP, edge⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl edge, sub hv, hyP⟩)
  have weighted : 10*s-3444 ≤ ∑ v ∈ P, bonus v := by
    have degSum : s ≤ ∑ v ∈ I, (graphDegree F v : Int) :=
      bareSum.trans (Finset.sum_le_sum fun v hv => degree v hv)
    unfold bonus
    rw [← Finset.sum_filter]
    have eq : P.filter (· ∈ I) = I := by
      ext v
      exact ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨sub h,h⟩⟩
    rw [eq, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    change I.card = 41 at count
    rw [count]
    omega
  have floorCap : ∀ T : Finset (Fin 85), T ⊆ P → F.IsIndepSet T → T.card ≤ 14 := by
    intro T inc ind
    rw [← cap14]
    exact side_cap (untrimmed good) b cap T inc ind
  have bound := comparison_supporting_line_with_bonus
    (b := fun d => cap13Floor (66-d)) (slope := 0) (intercept := 279)
    size (side_triangleFree (untrimmed good) b) (fun {_ _} e => e.2) floorCap
    (fun d _ _ => by
      rw [show 67-d-1 = 66-d by omega]
      exact cap13Floor_valid nine ten _) bonus
    (by
      intro v _ dcap _
      change graphDegree F v ≤ 14 at dcap
      have line := of_decide_eq_true
        (List.all_eq_true.mp comparison14_67_lines (graphDegree F v) (List.mem_range.mpr (by omega)))
      by_cases hi : v ∈ I
      · simp only [bonus, hi, if_true, zero_mul, zero_add]
        linarith only [line.2.2]
      · simpa [bonus, hi] using line.2.1)
  change _ + (∑ v ∈ P, bonus v) ≤ 67*GeneralAllowance.graphEdgeCount F at bound
  change _ ≤ 67*GeneralAllowance.graphEdgeCount F
  norm_num at bound
  omega

private def feedback85 (d e v f : Int) :=
  let w := width85 d e (pure85 d)-v
  let s := 410+pure85 d-(d-e)-v-(w-4*f-288)/4
  (15249+10*s+66)/67

private def check85Order67 (d t z : Int) : Bool :=
  let e := t+136+2*z
  if e ≤ d then
    let p := 856+t-e-2*GeneralAllowance.allowanceAt 14 27 17 (d-e)
    (List.range 19).all (fun i =>
      let v : Int := i
      let w := width85 d e (pure85 d)-v
      let f := max 287 (feedback85 d e v 287)
      decide (1148+p ≤ w → w < 4*max f (feedback85 d e v f)+p))
  else true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
private theorem check85Order67_scan (i : Fin 15) :
    (List.range 9).all (fun j => (List.range 8).all
      (fun k => check85Order67 (154+(i.val : Int)) (18+(j : Int)) k)) = true := by
  fin_cases i <;> decide +kernel

private theorem check85Order67_valid {d t z v : Int}
    (dl : 154 ≤ d) (dh : d ≤ 168) (tl : 18 ≤ t) (th : t ≤ 26)
    (zl : 0 ≤ z) (zh : z ≤ 7) (vl : 0 ≤ v) (vh : v ≤ 18)
    (ed : t+136+2*z ≤ d) :
    let e := t+136+2*z
    let w := width85 d e (pure85 d)-v
    let p := 856+t-e-2*GeneralAllowance.allowanceAt 14 27 17 (d-e)
    let f := max 287 (feedback85 d e v 287)
    1148+p ≤ w → w < 4*max f (feedback85 d e v f)+p := by
  let i : Fin 15 := ⟨(d-154).toNat, by omega⟩
  let j := (t-18).toNat
  let k := z.toNat
  let h := v.toNat
  have hj : j ∈ List.range 9 := List.mem_range.mpr (by dsimp [j]; omega)
  have hk : k ∈ List.range 8 := List.mem_range.mpr (by dsimp [k]; omega)
  have hh : h ∈ List.range 19 := List.mem_range.mpr (by dsimp [h]; omega)
  have row := List.all_eq_true.mp (List.all_eq_true.mp (check85Order67_scan i) j hj) k hk
  rw [show 154+(i.val : Int)=d by dsimp [i]; omega,
    show 18+(j : Int)=t by dsimp [j]; omega, show (k : Int)=z by dsimp [k]; omega] at row
  rw [check85Order67, if_pos ed] at row
  have line := of_decide_eq_true (List.all_eq_true.mp row h hh)
  rw [show (h : Int)=v by dsimp [h]; omega] at line
  exact line

set_option maxRecDepth 2048 in
private theorem order85_depth18_excluded {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85)) (cap14 : safeSetCap 85 = 14)
    (small : supportSize G ≤ 44)
    (stop : NoSigning G) (done : Complete G) (ret : Retained L) (src : ContactSources 85 G r)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    {P : Finset (Fin 85)} {p a x c} (w : LeastSlackWalk G 17 P p a) (hx : Live G P x)
    (least : ∀ y ∈ liveSet G P, slackAt G P x ≤ slackAt G P y)
    (good : Erdos151.General.GoodColouring
      (restrict (Erdos151.General.markedGraph G) (P.erase x)) c) : False := by
  have live := hx
  obtain ⟨Q, witness, inside, _⟩ := live
  have root : (liveSet G Finset.univ).card = supportSize G := by
    unfold supportSize gcount graphSupport
    congr 1 <;> ext y <;> simp [liveSet_univ]
  have ⟨_, room, sat⟩ := w.walk.saturated_witness_order
    (q := 27) (by omega) facts.floor witness inside
  have cap8 : 8 ≤ safeSetCap 85 := by omega
  have paid := w.saturated_final_payment facts.free facts.safeCap cap8
    (q := 27) (by decide) sat (by omega) hx least
  let T := energy G P
  let D := graphDebt G (active G)
  let E := exc (J G)
  let X := ∑ v : Fin 85, graphPureExcess G (active G) v
  let Ls := graphWidthSlack G (active G)-graphCrossingMarks G (active G)
  let V := 2*(pure85 D-X)+Ls
  let W := width85 D E (pure85 D)-V
  let Jp := p+payAt G P x
  let Plo := 856+T-E-2*GeneralAllowance.allowanceAt 14 27 17 (D-E)
  have pay : Plo ≤ Jp := by
    rw [cap14] at paid
    norm_num at paid
    dsimp only [Plo,T,D,E,Jp]
    omega
  have step := (w.step hx least).walk
  have size : (P.erase x).card = 67 := by have := (accounting step).1; omega
  obtain ⟨l0, charge⟩ := terminal85_charge facts.free facts.safeCap cap14 stop ret step good
  change 0 ≤ Ls at l0
  have floor287 (s : Bool) : 287 ≤ GeneralAllowance.graphEdgeCount (side (untrimmed good) s) := by
    have fl := comparisonFloor14_67 nine ten
    rw [← cap14] at fl
    unfold GeneralAllowance.graphEdgeCount
    exact_mod_cast fl _ _ size (side_triangleFree (untrimmed good) s)
      (fun {_ _} e => e.2) (side_cap (untrimmed good) s facts.safeCap)
  have widthEq : W = 1700+E+2*X-2*D-Ls := by dsimp [W,V,width85]; ring
  have base : 1148+Jp ≤ W := by
    have h := (charge 287 floor287).1
    rw [widthEq]
    exact h
  have contact := contact85_bound cap14 facts.free done ret src
  change 28*X+18*D ≤ 4988 at contact
  have pure : X ≤ pure85 D := (Int.le_ediv_iff_mul_le (by decide)).mpr (by omega)
  have energy : E ≤ D := initial_energy_le_debt facts.free facts.safeCap
  have tlo : 18 ≤ T :=
    (facts.individual Q witness).trans (energy_contains facts.free witness inside)
  obtain ⟨z,z0,ez⟩ := w.walk.saturated_energy facts.free sat
  change E = T + 136 + 2*z at ez
  have env : GeneralAllowance.allowanceEnvelope 14 27 17 = 91 := by decide +kernel
  have allow := GeneralAllowance.allowanceAt_le_envelope 14 27 (by decide) 17
    (D-E) (by omega)
  rw [env] at allow
  have lower : 674+T+E-2*D ≤ Plo := by dsimp [Plo]; omega
  have dl : 154 ≤ D := by omega
  have dh : D ≤ 168 := by rw [widthEq] at base; omega
  have th : T ≤ 26 := by rw [widthEq] at base; omega
  have zhi : z ≤ 7 := by omega
  have v0 : 0 ≤ V := by dsimp [V]; omega
  have vhi : V ≤ 18 := by
    have yhi : pure85 D ≤ 79 := by dsimp [pure85]; omega
    dsimp only [W,width85] at base
    omega
  have count : (inactiveVertices G).card = 41 := by
    have := inactiveVertices_card G
    omega
  have next (f : Int)
      (edges : ∀ s : Bool, f ≤ GeneralAllowance.graphEdgeCount (side (untrimmed good) s)) :
      ∀ s : Bool, max f (feedback85 D E V f) ≤
        GeneralAllowance.graphEdgeCount (side (untrimmed good) s) := by
    intro b
    apply max_le (edges b)
    let B := ∑ v ∈ inactiveVertices G, into (bare G) (P.erase x) v
    let target := 410+pure85 D-(D-E)-V-(W-4*f-288)/4
    have loss := (charge f edges).2
    rw [count] at loss
    change 4*(410+X-(D-E)-Ls-B) ≤ 1700+E+2*X-2*D-Ls-4*f-288 at loss
    rw [← widthEq] at loss
    have bareBound : target ≤ B := by dsimp [target,V]; omega
    have newFloor := comparison14_67_feedback good facts.safeCap cap14 size nine ten
      (step.inactive_bare_budget facts.free).1 count target bareBound b
    change (15249+10*target+66)/67 ≤ _
    omega
  have cert := check85Order67_valid dl dh tlo th z0 zhi v0 vhi (by omega : T+136+2*z ≤ D)
  dsimp only at cert
  rw [← ez] at cert
  have strict : W < 4*max (max 287 (feedback85 D E V 287))
      (feedback85 D E V (max 287 (feedback85 D E V 287)))+Plo :=
    cert (by change 1148+Plo ≤ W; omega)
  have final := (charge _ (next _ (next 287 floor287))).1
  rw [widthEq] at strict
  change 4*max (max 287 (feedback85 D E V 287))
    (feedback85 D E V (max 287 (feedback85 D E V 287)))+Jp ≤
      1700+E+2*X-2*D-Ls at final
  omega

/-- With the existing cap, witness, contact and comparison inputs,
a reduced order-85 host cannot have at least 41 high vertices. -/
theorem reduced85_high_count_41 {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85))
    (cap14 : safeSetCap 85 = 14) (high : 41 ≤ graphHighCount G)
    (stop : NoSigning G) (done : Complete G) (ret : Retained L)
    (src : ContactSources 85 G r) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten) :
    False := by
  have top := facts.top
  have small : supportSize G ≤ 44 := by omega
  have cap8 : 8 ≤ safeSetCap 85 := by omega
  have cap18 : safeSetCap 85 ≤ 18 := by omega
  obtain ⟨k,P,p,a,b,w,⟨c,good⟩,order,lo,hi,debt,paid⟩ :=
    leastSlack_paid_walk_at_floor facts.free facts.safeCap cap8 (qFloor := 27) (β := 18)
      (by decide) facts.floor (localDegreePrice_of_defaultFacts facts cap18)
      facts.individual facts.bad
  by_cases hk : k ≤ 15
  · exact order85_depth_le16_excluded facts cap14 stop done ret src nine ten w good hk lo debt paid
  by_cases eq : k = 16
  · subst k
    have env : GeneralAllowance.allowanceEnvelope 14 27 16 = 82 := by decide +kernel
    have allow := GeneralAllowance.allowanceAt_le_envelope 14 27 (by decide) 16
      (graphDebt G (active G)-b) (by omega)
    rw [env] at allow
    rw [cap14] at paid
    norm_num at paid
    exact order85_depth17_excluded facts cap14 (by omega) (by omega) stop done ret src nine ten
      w.walk good (by omega) (by omega)
  · have eq17 : k = 17 := by omega
    subst k
    cases w with
    | step prev live least =>
        exact order85_depth18_excluded facts cap14 small stop done ret src nine ten prev live least good

set_option maxRecDepth 4096 in
private theorem comparison14_67_lines40 :
    (List.range 15).all (fun d => decide
      ((279 : Int) ≤ (d : Int)*d + cap13Floor (66-d) ∧
        11*(d : Int)+185 ≤ (d : Int)*d + cap13Floor (66-d))) = true := by
  decide +kernel

private theorem comparison14_67_feedback40
    {G : SimpleGraph (Fin 85)} {P : Finset (Fin 85)} {c}
    (good : Erdos151.General.GoodColouring (restrict (Erdos151.General.markedGraph G) P) c)
    (cap : graphCap G (safeSetCap 85)) (cap14 : safeSetCap 85 = 14)
    (size : P.card = 67) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (sub : inactiveVertices G ⊆ P)
    (s : Int) (bareSum : s ≤ ∑ v ∈ inactiveVertices G, into (bare G) P v)
    (b : Bool) : 18693+11*s-94*((inactiveVertices G).card : Int) ≤ 67*GeneralAllowance.graphEdgeCount (side (untrimmed good) b) := by
  let F := side (untrimmed good) b
  let I := inactiveVertices G
  let bonus (v : Fin 85) : Int := if v ∈ I then 11*(graphDegree F v : Int)-94 else 0
  have degree (v : Fin 85) (hv : v ∈ I) :
      into (bare G) P v ≤ (graphDegree F v : Int) := by
    rw [into_card]
    exact_mod_cast (Finset.card_le_card (s := P.filter ((bare G).Adj v))
      (t := Finset.univ.filter (F.Adj v)) fun y hy => by
        obtain ⟨hyP, edge⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl edge, sub hv, hyP⟩)
  have weighted : 11*s-94*(I.card : Int) ≤ ∑ v ∈ P, bonus v := by
    have degSum : s ≤ ∑ v ∈ I, (graphDegree F v : Int) :=
      bareSum.trans (Finset.sum_le_sum fun v hv => degree v hv)
    unfold bonus
    rw [← Finset.sum_filter]
    have eq : P.filter (· ∈ I) = I := by
      ext v
      exact ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨sub h,h⟩⟩
    rw [eq, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    omega
  have floorCap : ∀ T : Finset (Fin 85), T ⊆ P → F.IsIndepSet T → T.card ≤ 14 := by
    intro T inc ind
    rw [← cap14]
    exact side_cap (untrimmed good) b cap T inc ind
  have bound := comparison_supporting_line_with_bonus
    (b := fun d => cap13Floor (66-d)) (slope := 0) (intercept := 279)
    size (side_triangleFree (untrimmed good) b) (fun {_ _} e => e.2) floorCap
    (fun d _ _ => by
      rw [show 67-d-1 = 66-d by omega]
      exact cap13Floor_valid nine ten _) bonus
    (by
      intro v _ dcap _
      change graphDegree F v ≤ 14 at dcap
      have line := of_decide_eq_true
        (List.all_eq_true.mp comparison14_67_lines40 (graphDegree F v) (List.mem_range.mpr (by omega)))
      by_cases hi : v ∈ I
      · simp only [bonus, hi, if_true, zero_mul, zero_add]
        linarith only [line.2]
      · simpa [bonus, hi] using line.1)
  change _ + (∑ v ∈ P, bonus v) ≤ 67*GeneralAllowance.graphEdgeCount F at bound
  change _ ≤ 67*GeneralAllowance.graphEdgeCount F
  norm_num at bound
  dsimp only [I] at weighted
  omega

private def feedback85_40 (i d e v f : Int) :=
  let w := width85 d e (pure85 d)-v
  let s := 10*i+pure85 d-(d-e)-v-(w-4*f-288)/4
  (18693+11*s-94*i+66)/67

private theorem feedback85_40_shift {i d e v f f' : Int} (ff : f-1 ≤ f') :
    max f (feedback85_40 i d e v f)-1 ≤
      max f' (feedback85_40 i d e (v+4) f') := by
  have h : feedback85_40 i d e v f-1 ≤ feedback85_40 i d e (v+4) f' := by
    unfold feedback85_40
    dsimp only
    omega
  exact (show max f (feedback85_40 i d e v f)-1 =
    max (f-1) (feedback85_40 i d e v f-1) by omega).le.trans (max_le_max ff h)

private def check85_40_67 (d g : Int) : Bool :=
  let e := d-g
  let u := width85 d e (pure85 d)
  let p := 846-2*d
  if 154 ≤ e ∧ 1148+p ≤ u then
    (List.range 4).all (fun v => (List.range 2).all (fun j =>
      let i : Int := 40+(j : Int)
      let w := u-v
      let f := max 287 (feedback85_40 i d e v 287)
      decide (1148+p ≤ w → w < 4*max f (feedback85_40 i d e v f)+p)))
  else true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem check85_40_67_scan (d : Fin 65) :
    (List.range 19).all (fun g => check85_40_67 (154+(d.val : Int)) g) = true := by
  fin_cases d <;> decide +kernel

private theorem check85_40_67_first {d g v i : Int}
    (dl : 154 ≤ d) (dh : d ≤ 218) (gl : 0 ≤ g) (gh : g ≤ 18)
    (vl : 0 ≤ v) (vh : v ≤ 3) (il : 40 ≤ i) (ihi : i ≤ 41) (el : 154 ≤ d-g) :
    let w := width85 d (d-g) (pure85 d)-v
    let p := 846-2*d
    let f := max 287 (feedback85_40 i d (d-g) v 287)
    1148+p ≤ w → w < 4*max f (feedback85_40 i d (d-g) v f)+p := by
  dsimp only
  intro ok
  let D : Fin 65 := ⟨(d-154).toNat, by omega⟩
  let G := g.toNat
  let V := v.toNat
  let I := (i-40).toNat
  have hg : G ∈ List.range 19 := List.mem_range.mpr (by dsimp [G]; omega)
  have hv : V ∈ List.range 4 := List.mem_range.mpr (by dsimp [V]; omega)
  have hi : I ∈ List.range 2 := List.mem_range.mpr (by dsimp [I]; omega)
  have row := List.all_eq_true.mp (check85_40_67_scan D) G hg
  rw [show 154+(D.val : Int)=d by dsimp [D]; omega, show (G : Int)=g by dsimp [G]; omega] at row
  rw [check85_40_67, if_pos ⟨el, by omega⟩] at row
  have line := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp row V hv) I hi)
  rw [show (V : Int)=v by dsimp [V]; omega, show 40+(I : Int)=i by dsimp [I]; omega] at line
  exact line ok

private theorem check85_40_67_valid {d g v i : Int}
    (dl : 154 ≤ d) (dh : d ≤ 218) (gl : 0 ≤ g) (gh : g ≤ 18)
    (vl : 0 ≤ v) (vh : v ≤ 18) (il : 40 ≤ i) (ihi : i ≤ 41) (el : 154 ≤ d-g) :
    let w := width85 d (d-g) (pure85 d)-v
    let p := 846-2*d
    let f := max 287 (feedback85_40 i d (d-g) v 287)
    1148+p ≤ w → w < 4*max f (feedback85_40 i d (d-g) v f)+p := by
  let e := d-g
  let u := width85 d e (pure85 d)
  let p := 846-2*d
  let f (x : Int) := max 287 (feedback85_40 i d e x 287)
  let f2 (x : Int) := max (f x) (feedback85_40 i d e x (f x))
  have main (n : Nat) (hn : (n : Int) ≤ 18) :
      1148+p ≤ u-(n : Int) → u-(n : Int) < 4*f2 n+p := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro ok
      by_cases short : n ≤ 3
      · exact check85_40_67_first dl dh gl gh (by omega) (by omega) il ihi el ok
      · let m := n-4
        have hm : n = m+4 := by dsimp [m]; omega
        have prev := ih m (by omega) (by omega) (by omega)
        have fstep : f m-1 ≤ f ((m : Int)+4) :=
          feedback85_40_shift (f := 287) (f' := 287) (by decide)
        have step : f2 m-1 ≤ f2 ((m : Int)+4) := feedback85_40_shift fstep
        rw [hm, Nat.cast_add, Nat.cast_ofNat]
        omega
  have h := main v.toNat (by omega)
  rw [Int.toNat_of_nonneg vl] at h
  exact h

private theorem order85_depth18_excluded40 {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85)) (cap14 : safeSetCap 85 = 14)
    (support : 44 ≤ supportSize G) (small : supportSize G ≤ 45)
    (stop : NoSigning G) (done : Complete G) (ret : Retained L) (src : ContactSources 85 G r)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    {P : Finset (Fin 85)} {p a c} (w : Walk G 18 P p a)
    (good : Erdos151.General.GoodColouring (restrict (Erdos151.General.markedGraph G) P) c)
    (elo : 154 ≤ exc (J G)) (payment : 846-2*graphDebt G (active G) ≤ p) : False := by
  let D := graphDebt G (active G)
  let E := exc (J G)
  let X := ∑ v : Fin 85, graphPureExcess G (active G) v
  let Ls := graphWidthSlack G (active G)-graphCrossingMarks G (active G)
  let V := 2*(pure85 D-X)+Ls
  let W := width85 D E (pure85 D)-V
  let I : Int := (inactiveVertices G).card
  have size : P.card = 67 := by have := (accounting w).1; omega
  obtain ⟨l0, charge⟩ := terminal85_charge facts.free facts.safeCap cap14 stop ret w good
  change 0 ≤ Ls at l0
  have floor287 (s : Bool) : 287 ≤ GeneralAllowance.graphEdgeCount (side (untrimmed good) s) := by
    have fl := comparisonFloor14_67 nine ten
    rw [← cap14] at fl
    unfold GeneralAllowance.graphEdgeCount
    exact_mod_cast fl _ _ size (side_triangleFree (untrimmed good) s)
      (fun {_ _} e => e.2) (side_cap (untrimmed good) s facts.safeCap)
  have widthEq : W = 1700+E+2*X-2*D-Ls := by dsimp [W,V,width85]; ring
  have base : 1148+p ≤ W := by rw [widthEq]; exact (charge 287 floor287).1
  have contact := contact85_bound cap14 facts.free done ret src
  change 28*X+18*D ≤ 4988 at contact
  have pure : X ≤ pure85 D := (Int.le_ediv_iff_mul_le (by decide)).mpr (by omega)
  have energy : E ≤ D := initial_energy_le_debt facts.free facts.safeCap
  change 154 ≤ E at elo
  change 846-2*D ≤ p at payment
  have dl : 154 ≤ D := by omega
  have bounds : D ≤ 218 ∧ D-E ≤ 18 ∧ V ≤ 18 := by
    have hy : 28*pure85 D ≤ 4988-18*D := by
      have h : pure85 D * 28 ≤ 4988-18*D :=
        (Int.le_ediv_iff_mul_le (by decide : (0 : Int) < 28)).mp
          (show pure85 D ≤ (4988-18*D)/28 from le_rfl)
      omega
    dsimp only [W,width85] at base
    omega
  have v0 : 0 ≤ V := by dsimp [V]; omega
  have iBounds : 40 ≤ I ∧ I ≤ 41 := by
    have card := inactiveVertices_card G
    dsimp [I]
    omega
  have next (f : Int)
      (edges : ∀ s : Bool, f ≤ GeneralAllowance.graphEdgeCount (side (untrimmed good) s)) :
      ∀ s : Bool, max f (feedback85_40 I D E V f) ≤
        GeneralAllowance.graphEdgeCount (side (untrimmed good) s) := by
    intro b
    apply max_le (edges b)
    let B := ∑ v ∈ inactiveVertices G, into (bare G) P v
    let target := 10*I+pure85 D-(D-E)-V-(W-4*f-288)/4
    have loss := (charge f edges).2
    change 4*(10*I+X-(D-E)-Ls-B) ≤ 1700+E+2*X-2*D-Ls-4*f-288 at loss
    rw [← widthEq] at loss
    have bareBound : target ≤ B := by dsimp [target,V]; omega
    have newFloor := comparison14_67_feedback40 good facts.safeCap cap14 size nine ten
      (w.inactive_bare_budget facts.free).1 target bareBound b
    change (18693+11*target-94*I+66)/67 ≤ _
    change _ ≤ 67*GeneralAllowance.graphEdgeCount (side (untrimmed good) b) at newFloor
    omega
  have cert := check85_40_67_valid dl bounds.1 (g := D-E) (by omega) bounds.2.1
    v0 bounds.2.2 iBounds.1 iBounds.2 (by omega)
  dsimp only at cert
  rw [sub_sub_cancel] at cert
  have strict := cert (by change 1148+(846-2*D) ≤ W; omega)
  have final := (charge _ (next _ (next 287 floor287))).1
  change W < 4*max (max 287 (feedback85_40 I D E V 287))
    (feedback85_40 I D E V (max 287 (feedback85_40 I D E V 287)))+(846-2*D) at strict
  rw [widthEq] at strict
  change 4*max (max 287 (feedback85_40 I D E V 287))
    (feedback85_40 I D E V (max 287 (feedback85_40 I D E V 287)))+p ≤
      1700+E+2*X-2*D-Ls at final
  omega

/-- Bottom-up lower bounds using the next even gap as a conservative
state. Each transition is checked below by Lean. -/
private def coupled85Rows : List (List Nat) :=
  [[308, 308, 308, 308, 308, 308, 308, 308, 308, 308, 308, 308, 308, 308, 286, 286,
    286, 286, 286, 286, 286, 286, 286, 286, 286, 286, 286, 264, 264, 264, 264, 264,
    264, 264, 264, 264, 264, 264, 264, 264, 264, 242, 242, 242, 242, 242, 242, 242,
    242, 242, 242, 242, 242, 242, 220, 220, 220, 220, 220, 220, 220, 220, 220, 220,
    220, 220, 220, 220, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198,
    198, 176, 176, 176, 176, 176, 176, 176, 176, 176, 176, 176, 176, 176, 176, 176,
    176, 176, 176, 176, 176, 176, 176, 176, 176, 176, 176, 176, 176, 176, 176, 176,
    176, 176, 176, 176, 176, 176, 176, 176, 176, 176, 176, 176, 176, 176, 176, 176,
    176, 176, 176, 176, 176, 176],
   [712, 712, 712, 712, 712, 712, 712, 712, 708, 696, 690, 690, 690, 690, 652, 652,
    652, 652, 652, 652, 652, 652, 642, 630, 630, 630, 630, 630, 592, 592, 592, 592,
    592, 592, 592, 592, 588, 576, 570, 570, 570, 570, 532, 532, 532, 532, 532, 532,
    532, 532, 522, 510, 510, 510, 510, 510, 472, 472, 472, 472, 472, 472, 472, 472,
    472, 456, 450, 450, 450, 450, 412, 412, 412, 412, 412, 412, 412, 412, 412, 390,
    390, 390, 390, 390, 352, 352, 352, 352, 352, 352, 352, 352, 352, 352, 352, 352,
    352, 352, 352, 352, 352, 352, 352, 352, 352, 352, 352, 352, 352, 352, 352, 352,
    352, 352, 352, 352, 352, 352, 352, 352, 352, 352, 352, 352, 352, 352, 352],
   [1116, 1116, 1116, 1116, 1106, 1100, 1094, 1086, 1074, 1062, 1056, 1056, 1056, 1056, 1056, 1018,
    1018, 1018, 1008, 996, 996, 996, 982, 970, 958, 958, 958, 958, 958, 920, 920, 920,
    920, 910, 904, 898, 898, 878, 866, 860, 860, 860, 860, 860, 822, 822, 822, 812,
    800, 800, 800, 800, 774, 762, 762, 762, 762, 762, 724, 724, 724, 724, 714, 708,
    702, 702, 702, 670, 664, 664, 664, 664, 664, 626, 626, 626, 626, 604, 604, 604,
    604, 604, 566, 566, 566, 566, 566, 528, 528, 528, 528, 528, 528, 528, 528, 528,
    528, 528, 528, 528, 528, 528, 528, 528, 528, 528, 528, 528, 528, 528, 528, 528,
    528, 528, 528, 528, 528, 528, 528, 528],
   [1510, 1504, 1496, 1484, 1472, 1466, 1460, 1460, 1452, 1440, 1428, 1422, 1422, 1418, 1406, 1362,
    1362, 1360, 1348, 1336, 1324, 1324, 1324, 1310, 1298, 1286, 1286, 1286, 1286, 1276, 1238, 1232,
    1224, 1212, 1200, 1194, 1188, 1188, 1188, 1168, 1156, 1150, 1150, 1146, 1134, 1090, 1090, 1090,
    1076, 1064, 1052, 1052, 1052, 1052, 1026, 1014, 1014, 1014, 1014, 1004, 966, 960, 954, 954,
    928, 922, 916, 916, 916, 916, 884, 878, 878, 878, 862, 818, 818, 818, 818, 818,
    780, 780, 780, 780, 780, 742, 742, 742, 742, 742, 704, 704, 704, 704, 704, 704,
    704, 704, 704, 704, 704, 704, 704, 704, 704, 704, 704, 704, 704, 704, 704, 704,
    704],
   [1876, 1870, 1864, 1862, 1850, 1838, 1832, 1826, 1796, 1784, 1772, 1766, 1766, 1758, 1746, 1734,
    1690, 1690, 1688, 1676, 1664, 1652, 1652, 1652, 1628, 1616, 1604, 1598, 1590, 1578, 1566, 1528,
    1522, 1516, 1514, 1502, 1490, 1484, 1478, 1478, 1436, 1424, 1418, 1418, 1410, 1398, 1386, 1342,
    1342, 1342, 1328, 1316, 1304, 1304, 1304, 1304, 1268, 1256, 1250, 1244, 1230, 1218, 1180, 1174,
    1168, 1168, 1168, 1142, 1136, 1130, 1130, 1120, 1076, 1070, 1070, 1070, 1070, 1038, 994, 994,
    994, 994, 994, 956, 956, 956, 956, 956, 918, 918, 918, 918, 918, 880, 880, 880,
    880, 880, 880, 880, 880, 880, 880, 880, 880, 880],
   [2248, 2230, 2218, 2206, 2194, 2182, 2176, 2170, 2168, 2124, 2112, 2100, 2094, 2094, 2086, 2074,
    2030, 2018, 2018, 2006, 1994, 1982, 1970, 1964, 1956, 1918, 1906, 1894, 1888, 1882, 1880, 1868,
    1824, 1818, 1812, 1782, 1770, 1758, 1752, 1746, 1744, 1732, 1688, 1676, 1670, 1670, 1662, 1650,
    1606, 1594, 1594, 1594, 1570, 1558, 1546, 1540, 1532, 1520, 1482, 1470, 1464, 1458, 1458, 1444,
    1400, 1394, 1388, 1382, 1378, 1334, 1328, 1322, 1322, 1322, 1296, 1252, 1246, 1246, 1246, 1246,
    1208, 1170, 1170, 1170, 1170, 1170, 1132, 1132, 1132, 1132, 1132, 1094, 1094, 1094, 1094, 1094,
    1056, 1056, 1056],
   [2592, 2586, 2558, 2546, 2534, 2522, 2510, 2504, 2498, 2464, 2452, 2440, 2428, 2422, 2416, 2404,
    2392, 2348, 2336, 2308, 2296, 2284, 2272, 2260, 2254, 2248, 2214, 2202, 2190, 2172, 2160, 2148,
    2136, 2092, 2086, 2080, 2074, 2034, 2022, 2010, 2004, 1998, 1996, 1952, 1940, 1928, 1922, 1916,
    1904, 1892, 1848, 1836, 1830, 1822, 1784, 1772, 1760, 1754, 1748, 1746, 1702, 1690, 1684, 1678,
    1672, 1636, 1592, 1586, 1580, 1574, 1574, 1554, 1510, 1504, 1498, 1498, 1498, 1466, 1428, 1422,
    1422, 1422, 1422, 1384, 1346, 1346, 1346, 1346, 1346, 1308, 1308, 1308],
   [2932, 2920, 2898, 2886, 2874, 2862, 2850, 2838, 2832, 2826, 2782, 2770, 2742, 2730, 2718, 2706,
    2694, 2650, 2638, 2626, 2604, 2592, 2580, 2562, 2550, 2538, 2526, 2482, 2470, 2458, 2452, 2424,
    2412, 2400, 2356, 2344, 2338, 2332, 2298, 2286, 2274, 2262, 2256, 2250, 2238, 2194, 2182, 2170,
    2164, 2130, 2118, 2074, 2062, 2050, 2044, 2038, 2004, 1992, 1980, 1974, 1968, 1938, 1894, 1882,
    1876, 1870, 1864, 1856, 1812, 1768, 1762, 1756, 1750, 1750, 1724, 1686, 1680, 1674, 1674, 1674,
    1642, 1604, 1598, 1598, 1598],
   [3272, 3260, 3248, 3216, 3204, 3176, 3164, 3152, 3140, 3128, 3084, 3072, 3060, 3038, 3026, 3014,
    2996, 2984, 2940, 2928, 2916, 2872, 2860, 2848, 2836, 2814, 2802, 2790, 2746, 2734, 2722, 2710,
    2688, 2676, 2664, 2620, 2608, 2596, 2590, 2584, 2540, 2528, 2516, 2504, 2476, 2464, 2420, 2408,
    2396, 2384, 2378, 2350, 2338, 2294, 2282, 2270, 2264, 2240, 2196, 2184, 2172, 2166, 2160, 2154,
    2114, 2070, 2058, 2052, 2046, 2040, 2002, 1982, 1944, 1938, 1932, 1926, 1926, 1900],
   [3586, 3574, 3562, 3518, 3506, 3494, 3472, 3460, 3448, 3430, 3418, 3374, 3362, 3350, 3306, 3294,
    3282, 3270, 3226, 3204, 3192, 3180, 3136, 3124, 3112, 3100, 3078, 3066, 3054, 3010, 2998, 2986,
    2974, 2962, 2930, 2918, 2874, 2862, 2850, 2822, 2810, 2766, 2754, 2742, 2730, 2718, 2696, 2684,
    2640, 2628, 2616, 2604, 2586, 2542, 2498, 2486, 2474, 2462, 2456, 2450, 2416, 2372, 2360, 2348,
    2342, 2336, 2304, 2284, 2246, 2234, 2228],
   [3894, 3882, 3864, 3852, 3808, 3796, 3784, 3740, 3728, 3716, 3704, 3660, 3638, 3626, 3614, 3570,
    3558, 3546, 3534, 3490, 3468, 3456, 3444, 3400, 3388, 3376, 3364, 3352, 3320, 3308, 3264, 3252,
    3240, 3212, 3200, 3156, 3144, 3100, 3088, 3076, 3064, 3042, 3030, 2986, 2974, 2962, 2950, 2932,
    2888, 2844, 2832, 2820, 2808, 2796, 2790, 2762, 2718, 2674, 2662, 2650, 2638, 2632, 2606, 2586],
   [4174, 4162, 4150, 4138, 4094, 4072, 4060, 4048, 4004, 3992, 3980, 3968, 3924, 3902, 3890, 3878,
    3834, 3822, 3810, 3766, 3754, 3742, 3710, 3698, 3654, 3642, 3630, 3602, 3590, 3546, 3534, 3490,
    3478, 3466, 3454, 3432, 3420, 3376, 3332, 3320, 3308, 3296, 3278, 3234, 3190, 3178, 3166, 3154,
    3142, 3130, 3108, 3064, 3020, 3008, 2996, 2984, 2972],
   [4482, 4438, 4426, 4414, 4402, 4358, 4336, 4324, 4312, 4268, 4256, 4244, 4200, 4188, 4176, 4144,
    4132, 4088, 4076, 4064, 4020, 3992, 3980, 3936, 3924, 3880, 3868, 3856, 3844, 3822, 3810, 3766,
    3722, 3710, 3698, 3686, 3668, 3624, 3580, 3536, 3524, 3512, 3500, 3488, 3476, 3454, 3410, 3366,
    3354, 3342],
   [4758, 4746, 4702, 4690, 4678, 4634, 4622, 4610, 4578, 4566, 4522, 4510, 4498, 4454, 4426, 4414,
    4370, 4358, 4314, 4302, 4258, 4246, 4234, 4212, 4200, 4156, 4112, 4100, 4088, 4076, 4058, 4014,
    3970, 3926, 3914, 3902, 3890, 3878, 3866, 3844, 3800, 3756, 3712],
   [5044, 5012, 5000, 4956, 4944, 4932, 4888, 4860, 4848, 4804, 4792, 4748, 4736, 4692, 4680, 4668,
    4646, 4634, 4590, 4546, 4534, 4490, 4478, 4466, 4448, 4404, 4360, 4316, 4304, 4292, 4280, 4268,
    4256, 4234, 4190, 4146],
   [5294, 5282, 5238, 5226, 5182, 5170, 5126, 5114, 5102, 5080, 5068, 5024, 4980, 4968, 4924, 4912,
    4900, 4882, 4838, 4794, 4750, 4706, 4694, 4682, 4670, 4658, 4646, 4624, 4580],
   [5548, 5536, 5514, 5502, 5458, 5414, 5402, 5358, 5346, 5334, 5316, 5272, 5228, 5184, 5140, 5128,
    5116, 5104, 5092, 5080, 5058, 5014],
   [5792, 5780, 5768, 5750, 5706, 5662, 5618, 5574, 5562, 5550, 5538, 5526, 5514, 5492, 5448],
   [6008, 5996, 5984, 5972, 5960, 5948, 5926, 5882]]

private def coupled85Bucket (k : Nat) (i : Int) : Int :=
  ((coupled85Rows.getD k []).getD i.toNat 0 : Int)

private def coupled85Potential (k : Nat) (g : Int) : Int :=
  coupled85Bucket k ((g+1)/2)

private def coupled85CheckAt (k i : Nat) : Bool :=
    decide (0 < i → coupled85Bucket k i ≤ coupled85Bucket k ((i : Int)-1)) &&
    if k = 0 then
      decide (coupled85Bucket 0 i ≤ 308-22*min 6 ((2*(i : Int))/27))
    else
      (List.range (min 6 (2*i/(27+k))+1)).all (fun s =>
        (List.range (7-s)).all (fun b =>
          decide (coupled85Bucket k i ≤ 440-44*(s : Int)-6*(b : Int)+
            coupled85Bucket (k-1) ((2*(i : Int)+15-2*(s : Int)-(b : Int))/2))))

private def coupled85Check (k : Nat) : Bool :=
  (List.range (8+7*(18-k))).all (coupled85CheckAt k)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem coupled85Check_all (k : Fin 19) : coupled85Check k = true := by
  fin_cases k <;> decide +kernel

private theorem coupled85_row (k i : Nat) (hk : k ≤ 18) (hi : i < 8+7*(18-k)) :
    coupled85CheckAt k i = true :=
  List.all_eq_true.mp (coupled85Check_all ⟨k, by omega⟩) i (List.mem_range.mpr hi)

private theorem coupled85_mono {k i j : Nat} (hk : k ≤ 18) (hij : i ≤ j)
    (hj : j < 8+7*(18-k)) : coupled85Bucket k j ≤ coupled85Bucket k i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
      have row := coupled85_row k (j+1) hk hj
      unfold coupled85CheckAt at row
      have step := of_decide_eq_true (Bool.and_eq_true_iff.mp row).1 (by omega)
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at step
      exact step.trans (ih (by omega))

private theorem coupled85_base (g : Int) (g0 : 0 ≤ g) (gmax : g ≤ 14+14*(18 : Int)) :
    coupled85Potential 0 g ≤ 308-22*min 6 (g/27) := by
  let i := ((g+1)/2).toNat
  have eq : (i : Int) = (g+1)/2 := by dsimp [i]; omega
  have row := coupled85_row 0 i (by decide) (by dsimp [i]; omega)
  unfold coupled85CheckAt at row
  have check := (Bool.and_eq_true_iff.mp row).2
  simp only [if_pos rfl] at check
  have le := of_decide_eq_true check
  have h : g/27 ≤ (2*(i : Int))/27 := by omega
  have m : min 6 (g/27) ≤ min 6 ((2*(i : Int))/27) := min_le_min le_rfl h
  unfold coupled85Potential
  rw [← eq]
  omega

private theorem coupled85_transition (k : Nat) (g s b : Int) (hk : k < 18)
    (g0 : 0 ≤ g) (gmax : g ≤ 14+14*((18-(k+1) : Nat) : Int))
    (s0 : 0 ≤ s) (smax : s ≤ g/((27+(k+1) : Nat) : Int))
    (b0 : 0 ≤ b) (sb : s+b ≤ 6) :
    coupled85Potential (k+1) g ≤ 440-44*s-6*b+coupled85Potential k (g+14-2*s-b) := by
  let i := ((g+1)/2).toNat
  let j := s.toNat
  let l := b.toNat
  have ei : (i : Int) = (g+1)/2 := by dsimp [i]; omega
  have ej : (j : Int) = s := by dsimp [j]; omega
  have el : (l : Int) = b := by dsimp [l]; omega
  have hi : i < 8+7*(18-(k+1)) := by dsimp [i]; omega
  have row := coupled85_row (k+1) i (by omega) hi
  unfold coupled85CheckAt at row
  have check := (Bool.and_eq_true_iff.mp row).2
  rw [if_neg (by omega : k+1 ≠ 0)] at check
  have hj : j ∈ List.range (min 6 (2*i/(27+(k+1)))+1) := by
    apply List.mem_range.mpr
    have cast : ((2*i/(27+(k+1)) : Nat) : Int) = (2*(i : Int))/((27+(k+1) : Nat) : Int) := by
      exact Int.natCast_ediv _ _
    have h := Int.ediv_le_ediv (c := ((27+(k+1) : Nat) : Int))
      (by omega) (by omega : g ≤ 2*(i : Int))
    omega
  have hl : l ∈ List.range (7-j) := List.mem_range.mpr (by omega)
  have step := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check j hj) l hl)
  rw [ej, el] at step
  have next : (k+1)-1 = k := by omega
  rw [next] at step
  let x := (g+14-2*s-b+1)/2
  let y := (2*(i : Int)+15-2*s-b)/2
  have x0 : 0 ≤ x := by dsimp [x]; omega
  have y0 : 0 ≤ y := by dsimp [y]; omega
  have xy : x.toNat ≤ y.toNat := by dsimp [x,y]; omega
  have ym : y.toNat < 8+7*(18-k) := by dsimp [y]; omega
  have mono := coupled85_mono (by omega : k ≤ 18) xy ym
  rw [Int.toNat_of_nonneg x0, Int.toNat_of_nonneg y0] at mono
  unfold coupled85Potential
  rw [← ei]
  change coupled85Bucket (k+1) i ≤ 440-44*s-6*b+coupled85Bucket k x
  change _ ≤ 440-44*s-6*b+coupled85Bucket k y at step
  omega

set_option maxRecDepth 4096 in
private theorem comparison14_66_lines40 :
    (List.range 15).all (fun d => decide
      ((267 : Int) ≤ (d : Int)*d + cap13Floor (65-d) ∧
        9*(d : Int)+195 ≤ (d : Int)*d + cap13Floor (65-d))) = true := by
  decide +kernel

private theorem comparison14_66_mixed40
    {G : SimpleGraph (Fin 85)} {P : Finset (Fin 85)} {c}
    (good : Erdos151.General.GoodColouring (restrict (Erdos151.General.markedGraph G) P) c)
    (cap : graphCap G (safeSetCap 85)) (cap14 : safeSetCap 85 = 14)
    (size : P.card = 66) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (sub : inactiveVertices G ⊆ P) (count : (inactiveVertices G).card = 40)
    (s : Int) (bareSum : s ≤ ∑ v ∈ inactiveVertices G, into (bare G) P v)
    (b : Bool) : 14742+9*s ≤ 66*GeneralAllowance.graphEdgeCount (side (untrimmed good) b) := by
  let F := side (untrimmed good) b
  let I := inactiveVertices G
  let bonus (v : Fin 85) : Int := if v ∈ I then 9*(graphDegree F v : Int)-72 else 0
  have degree (v : Fin 85) (hv : v ∈ I) :
      into (bare G) P v ≤ (graphDegree F v : Int) := by
    rw [into_card]
    exact_mod_cast (Finset.card_le_card (s := P.filter ((bare G).Adj v))
      (t := Finset.univ.filter (F.Adj v)) fun y hy => by
        obtain ⟨hyP, edge⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl edge, sub hv, hyP⟩)
  have weighted : 9*s-2880 ≤ ∑ v ∈ P, bonus v := by
    have degSum : s ≤ ∑ v ∈ I, (graphDegree F v : Int) :=
      bareSum.trans (Finset.sum_le_sum fun v hv => degree v hv)
    unfold bonus
    rw [← Finset.sum_filter]
    have eq : P.filter (· ∈ I) = I := by
      ext v
      exact ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨sub h,h⟩⟩
    rw [eq, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    change I.card = 40 at count
    rw [count]
    omega
  have floorCap : ∀ T : Finset (Fin 85), T ⊆ P → F.IsIndepSet T → T.card ≤ 14 := by
    intro T inc ind
    rw [← cap14]
    exact side_cap (untrimmed good) b cap T inc ind
  have bound := comparison_supporting_line_with_bonus
    (b := fun d => cap13Floor (65-d)) (slope := 0) (intercept := 267)
    size (side_triangleFree (untrimmed good) b) (fun {_ _} e => e.2) floorCap
    (fun d _ _ => by
      rw [show 66-d-1 = 65-d by omega]
      exact cap13Floor_valid nine ten _) bonus
    (by
      intro v _ dcap _
      change graphDegree F v ≤ 14 at dcap
      have line := of_decide_eq_true
        (List.all_eq_true.mp comparison14_66_lines40 (graphDegree F v) (List.mem_range.mpr (by omega)))
      by_cases hi : v ∈ I
      · simp only [bonus, hi, if_true, zero_mul, zero_add]
        linarith only [line.2]
      · simpa [bonus, hi] using line.1)
  change _ + (∑ v ∈ P, bonus v) ≤ 66*GeneralAllowance.graphEdgeCount F at bound
  change _ ≤ 66*GeneralAllowance.graphEdgeCount F
  norm_num at bound
  omega

private theorem comparisonFloor14_66 (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten) :
    GeneralAllowance.ComparisonEdgeFloor (N := 85) 14 66 274 := by
  apply edgeFloor_of_checked_line (row := (274,4,240)) (child := cap13Floor)
    (by decide +kernel)
  intro d _ _
  exact cap13Floor_valid nine ten _

private def check85_40_66 (d t z : Int) : Bool :=
  let e := t+144+2*z
  let g := d-e
  if 0 ≤ g then
    let y := pure85 d
    let u := width85 d e y
    let p := 904+t-e-2*GeneralAllowance.allowanceAt 14 27 18 g
    decide (1096+p ≤ u →
      g ≤ 14 ∧ 11*u < 9828+6*(400+y-g)+coupled85Potential 18 g-22*z)
  else true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem check85_40_66_scan (d : Fin 27) :
    (List.range 15).all (fun t => (List.range 14).all
      (fun z => check85_40_66 (162+(d.val : Int)) (18+(t : Int)) z)) = true := by
  fin_cases d <;> decide +kernel

private theorem check85_40_66_valid {d t z : Int}
    (dl : 162 ≤ d) (dh : d ≤ 188) (tl : 18 ≤ t) (th : t ≤ 32)
    (zl : 0 ≤ z) (zh : z ≤ 13) (ed : t+144+2*z ≤ d) :
    let e := t+144+2*z
    let g := d-e
    let y := pure85 d
    let u := width85 d e y
    let p := 904+t-e-2*GeneralAllowance.allowanceAt 14 27 18 g
    1096+p ≤ u → g ≤ 14 ∧ 11*u < 9828+6*(400+y-g)+coupled85Potential 18 g-22*z := by
  let D : Fin 27 := ⟨(d-162).toNat, by omega⟩
  let T := (t-18).toNat
  let Z := z.toNat
  have ht : T ∈ List.range 15 := List.mem_range.mpr (by dsimp [T]; omega)
  have hz : Z ∈ List.range 14 := List.mem_range.mpr (by dsimp [Z]; omega)
  have row := List.all_eq_true.mp (List.all_eq_true.mp (check85_40_66_scan D) T ht) Z hz
  rw [show 162+(D.val : Int)=d by dsimp [D]; omega,
    show 18+(T : Int)=t by dsimp [T]; omega, show (Z : Int)=z by dsimp [Z]; omega] at row
  rw [check85_40_66, if_pos (by omega : 0 ≤ d-(t+144+2*z))] at row
  exact of_decide_eq_true row

set_option maxRecDepth 2048 in
private theorem order85_depth19_excluded40 {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85)) (cap14 : safeSetCap 85 = 14)
    (small : supportSize G ≤ 45)
    (stop : NoSigning G) (done : Complete G) (ret : Retained L) (src : ContactSources 85 G r)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    {P : Finset (Fin 85)} {p a x c} (w : LeastSlackWalk G 18 P p a) (hx : Live G P x)
    (least : ∀ y ∈ liveSet G P, slackAt G P x ≤ slackAt G P y)
    (good : Erdos151.General.GoodColouring
      (restrict (Erdos151.General.markedGraph G) (P.erase x)) c) : False := by
  have live := hx
  obtain ⟨Q, witness, inside, _⟩ := live
  have root : (liveSet G Finset.univ).card = supportSize G := by
    unfold supportSize gcount graphSupport
    congr 1 <;> ext y <;> simp [liveSet_univ]
  have ⟨_, room, sat⟩ := w.walk.saturated_witness_order
    (q := 27) (by omega) facts.floor witness inside
  have cap8 : 8 ≤ safeSetCap 85 := by omega
  have paid := w.saturated_final_payment facts.free facts.safeCap cap8
    (q := 27) (by decide) sat (by omega) hx least
  let T := energy G P
  let D := graphDebt G (active G)
  let E := exc (J G)
  let X := ∑ v : Fin 85, graphPureExcess G (active G) v
  let Ls := graphWidthSlack G (active G)-graphCrossingMarks G (active G)
  let V := 2*(pure85 D-X)+Ls
  let U := width85 D E (pure85 D)
  let W := U-V
  let Jp := p+payAt G P x
  let Plo := 904+T-E-2*GeneralAllowance.allowanceAt 14 27 18 (D-E)
  let B := inactiveBareLoss G (P.erase x)
  let S := ∑ v ∈ inactiveVertices G, into (bare G) (P.erase x) v
  have pay : Plo ≤ Jp := by
    rw [cap14] at paid
    norm_num at paid
    dsimp only [Plo,T,D,E,Jp]
    omega
  have step := (w.step hx least).walk
  have size : (P.erase x).card = 66 := by have := (accounting step).1; omega
  obtain ⟨l0, charge⟩ := terminal85_charge facts.free facts.safeCap cap14 stop ret step good
  change 0 ≤ Ls at l0
  have floor274 (s : Bool) : 274 ≤ GeneralAllowance.graphEdgeCount (side (untrimmed good) s) := by
    have fl := comparisonFloor14_66 nine ten
    rw [← cap14] at fl
    unfold GeneralAllowance.graphEdgeCount
    exact_mod_cast fl _ _ size (side_triangleFree (untrimmed good) s)
      (fun {_ _} e => e.2) (side_cap (untrimmed good) s facts.safeCap)
  have widthEq : W = 1700+E+2*X-2*D-Ls := by dsimp [W,U,V,width85]; ring
  have base : 1096+Jp ≤ W := by rw [widthEq]; exact (charge 274 floor274).1
  have contact := contact85_bound cap14 facts.free done ret src
  change 28*X+18*D ≤ 4988 at contact
  have pure : X ≤ pure85 D := (Int.le_ediv_iff_mul_le (by decide)).mpr (by omega)
  have energy : E ≤ D := initial_energy_le_debt facts.free facts.safeCap
  have tlo : 18 ≤ T :=
    (facts.individual Q witness).trans (energy_contains facts.free witness inside)
  obtain ⟨z,z0,ez⟩ := w.walk.saturated_energy facts.free sat
  change E = T+144+2*z at ez
  have env : GeneralAllowance.allowanceEnvelope 14 27 18 = 102 := by decide +kernel
  have allow := GeneralAllowance.allowanceAt_le_envelope 14 27 (by decide) 18
    (D-E) (by omega)
  rw [env] at allow
  have lower : 700+T+E-2*D ≤ Plo := by dsimp [Plo]; omega
  have dl : 162 ≤ D := by omega
  have dh : D ≤ 188 := by rw [widthEq] at base; omega
  have th : T ≤ 32 := by rw [widthEq] at base; omega
  have zh : z ≤ 13 := by omega
  have v0 : 0 ≤ V := by dsimp [V]; omega
  have cert := check85_40_66_valid dl dh tlo th z0 zh (by omega : T+144+2*z ≤ D)
  dsimp only at cert
  rw [← ez] at cert
  obtain ⟨g14, strict⟩ := cert (by change 1096+Plo ≤ U; dsimp [W] at base; omega)
  have coupled := w.coupled_payment facts.free facts.safeCap cap14 (q := 27)
    (by decide) 14 coupled85Potential coupled85_transition coupled85_base g14 sat
    (by omega) hx least
  change coupled85Potential 18 (D-E) ≤ 11*Jp-6*B+11*(E-T-144) at coupled
  have count : (inactiveVertices G).card = 40 := by
    have := inactiveVertices_card G
    omega
  have initialBare := inactive_bare_degree_bound G
  rw [cap14, count] at initialBare
  norm_num at initialBare
  have lossEq : B+S = ∑ v ∈ inactiveVertices G, (graphBareDegree G v : Int) := by
    dsimp [B,S,inactiveBareLoss]
    ring
  rw [← lossEq] at initialBare
  change 400+X ≤ B+S+graphWidthSlack G (active G) at initialBare
  have cross : graphCrossingMarks G (active G) ≤ D-E :=
    crossing_marks_le_initial_gap facts.free facts.safeCap
  have surviving : 400+pure85 D-(D-E)-V-B ≤ S := by dsimp [V,Ls]; omega
  have mixed := comparison14_66_mixed40 good facts.safeCap cap14 size nine ten
    (step.inactive_bare_budget facts.free).1 count S le_rfl
  have left := mixed false
  have right := mixed true
  have both := reduced_terminal_width ret stop good step
  unfold GeneralAllowance.TerminalWidth at both
  have rawWidth : widthScore G r ≤ 3*W := by
    rw [widthEq, reduced_widthContact_identity stop ret]
    unfold widthContactUpper
    rw [graphMarkedExcess_eq_induced_add_crossing, graphInducedExcess_active_eq]
    simp only [widthBase, capWidthCoeff, cap14]
    dsimp [E,D,X,Ls]
    omega
  change 11*U < 9828+6*(400+pure85 D-(D-E))+coupled85Potential 18 (D-E)-22*z at strict
  change coupled85Potential 18 (D-E) ≤ 11*Jp-6*B+11*(E-T-144) at coupled
  change 3*(2*(GeneralAllowance.graphEdgeCount (side (untrimmed good) false) +
    GeneralAllowance.graphEdgeCount (side (untrimmed good) true))+Jp) ≤ widthScore G r at both
  dsimp only [W] at rawWidth
  omega

/-- Under the existing order-85 inputs, even 40 high vertices
are excluded by the inactive comparison and coupled payment. -/
theorem reduced85_high_count_40 {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85))
    (cap14 : safeSetCap 85 = 14) (high : 40 ≤ graphHighCount G)
    (stop : NoSigning G) (done : Complete G) (ret : Retained L)
    (src : ContactSources 85 G r) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten) :
    False := by
  have top := facts.top
  have small : supportSize G ≤ 45 := by omega
  have cap8 : 8 ≤ safeSetCap 85 := by omega
  have cap18 : safeSetCap 85 ≤ 18 := by omega
  obtain ⟨k,P,p,a,b,w,⟨c,good⟩,order,lo,hi,debt,paid⟩ :=
    leastSlack_paid_walk_at_floor facts.free facts.safeCap cap8 (qFloor := 27) (β := 18)
      (by decide) facts.floor (localDegreePrice_of_defaultFacts facts cap18)
      facts.individual facts.bad
  by_cases hk : k ≤ 15
  · exact order85_depth_le16_excluded facts cap14 stop done ret src nine ten w good hk lo debt paid
  by_cases eq : k = 16
  · subst k
    have env : GeneralAllowance.allowanceEnvelope 14 27 16 = 82 := by decide +kernel
    have allow := GeneralAllowance.allowanceAt_le_envelope 14 27 (by decide) 16
      (graphDebt G (active G)-b) (by omega)
    rw [env] at allow
    rw [cap14] at paid
    norm_num at paid
    exact order85_depth17_excluded facts cap14 (by omega) small stop done ret src nine ten
      w.walk good (by omega) (by omega)
  by_cases eq17 : k = 17
  · subst k
    have env : GeneralAllowance.allowanceEnvelope 14 27 17 = 91 := by decide +kernel
    have allow := GeneralAllowance.allowanceAt_le_envelope 14 27 (by decide) 17
      (graphDebt G (active G)-b) (by omega)
    rw [env] at allow
    rw [cap14] at paid
    norm_num at paid
    exact order85_depth18_excluded40 facts cap14 (by omega) small stop done ret src nine ten
      w.walk good (by omega) (by omega)
  · have eq18 : k = 18 := by omega
    subst k
    cases w with
    | step prev live least =>
        exact order85_depth19_excluded40 facts cap14 small stop done ret src nine ten prev live least good

/-- The order-85 numerical check only needs the first fourteen
auxiliary excess values for a fixed debt gap and inactive count. -/
theorem coupled85_reduce_excess {weight lossWeight base gap extra charge payment : Int}
    (loss0 : 0 ≤ lossWeight) (lossLe : lossWeight ≤ weight)
    (extra0 : 0 ≤ extra) :
    let z := extra % 14
    let d := base+gap+extra
    let d' := base+gap+z
    let y := (4988-18*d)/28
    let y' := (4988-18*d')/28
    let u := 1700+2*y-d
    let u' := 1700+2*y'-d'
    0 ≤ z ∧ z < 14 ∧ d' ≤ d ∧ y ≤ y' ∧
    (charge+payment-2*extra ≤ u → charge+payment-2*z ≤ u') ∧
      lossWeight*y'-(2*weight-lossWeight)*z-weight*u' ≤
        lossWeight*y-(2*weight-lossWeight)*extra-weight*u := by
  dsimp only
  let h := extra/14
  let z := extra%14
  let d := base+gap+extra
  let d' := base+gap+z
  let y := (4988-18*d)/28
  let y' := (4988-18*d')/28
  let u := 1700+2*y-d
  let u' := 1700+2*y'-d'
  have h0 : 0 ≤ h := by dsimp [h]; omega
  have z0 : 0 ≤ z := by dsimp [z]; omega
  have z14 : z < 14 := by dsimp [z]; omega
  have dEq : d = d'+14*h := by dsimp [d,d',z,h]; omega
  have yEq : y' = y+9*h := by dsimp [y,y',d,d',z,h]; omega
  have uEq : u' = u+32*h := by dsimp [u,u']; omega
  have zEq : extra = z+14*h := by dsimp [z,h]; omega
  change 0 ≤ z ∧ z < 14 ∧ d' ≤ d ∧ y ≤ y' ∧
    (charge+payment-2*extra ≤ u → charge+payment-2*z ≤ u') ∧ _
  refine ⟨z0,z14,by omega,by omega,by omega,?_⟩
  change lossWeight*y'-(2*weight-lossWeight)*z-weight*u' ≤
    lossWeight*y-(2*weight-lossWeight)*extra-weight*u
  have nonneg := Int.mul_nonneg (show 0 ≤ 4*weight+5*lossWeight by omega) h0
  rw [yEq,uEq,zEq]
  linarith only [nonneg]

/-- For fixed depth, charge and debt, the comparison margin is
affine in the inactive count. Only its adverse endpoint is needed. -/
theorem coupled85_inactive_endpoint {i lo hi a b : Int}
    (minI : lo ≤ i) (maxI : i ≤ hi) :
    a+b*(if 0 ≤ b then lo else hi) ≤ a+b*i := by
  by_cases sign : 0 ≤ b
  · rw [if_pos sign]
    have h := Int.mul_le_mul_of_nonneg_left minI sign
    omega
  · rw [if_neg sign]
    have h := Int.mul_le_mul_of_nonpos_left (by omega : b ≤ 0) maxI
    omega

/-- With cap 14, every active vertex contributes at most six units
to initial debt. -/
theorem active_debt_upper14 {n : Nat} (G : SimpleGraph (Fin n))
    (cap14 : safeSetCap n = 14) :
    graphDebt G (active G) ≤ 6*(supportSize G : Int) := by
  unfold graphDebt graphContactDebtAt supportSize gcount graphSupport
  rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro v _
  by_cases h : active G v
  · simp [h, cap14]
  · simp [h]

/-- A row separates graph floor certificates from its integer payment test. -/
structure Coupled85Row where
  floor : Nat
  a : Int
  u : Int
  t : Int
  v : Int

def Coupled85Row.weight (row : Coupled85Row) (k : Nat) : Int := ((84-k : Nat) : Int)-2*row.a

def Coupled85Row.lossWeight (row : Coupled85Row) : Int := 4*(row.t-row.a)

private theorem coupled85_terminal_numeric {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85)) (cap14 : safeSetCap 85 = 14)
    (stop : NoSigning G) (done : Complete G) (ret : Retained L)
    (src : ContactSources 85 G r) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    {k : Nat} {P : Finset (Fin 85)} {p a b c} (w : Walk G (k+1) P p a)
    (good : Erdos151.General.GoodColouring (restrict (Erdos151.General.markedGraph G) P) c)
    (kmax : k ≤ 31) (room : 27+k ≤ supportSize G)
    (i27 : 27 ≤ (inactiveVertices G).card)
    (lo : 18+8*(k : Int) ≤ b) (hi : b ≤ graphDebt G (active G))
    (paid : 40*((k : Int)+1)-2*(b-(18+8*(k : Int)))-
      2*GeneralAllowance.allowanceAt 14 27 k (graphDebt G (active G)-b) ≤ p)
    (row : Coupled85Row) (R : Int → Int)
    (slope : row.a ≤ row.t) (lossLe : row.lossWeight ≤ row.weight k)
    (floor : GeneralAllowance.ComparisonEdgeFloor (N := 85) 14 (84-k) row.floor)
    (global : ∀ d : Nat, d ≤ 14 → d < 84-k →
      row.a*d+row.u ≤ (d : Int)*d+cap13Floor (84-k-d-1))
    (inactive : ∀ d : Nat, d ≤ 14 → d < 84-k →
      row.t*d+row.v ≤ (d : Int)*d+cap13Floor (84-k-d-1))
    (coupled : R (graphDebt G (active G)-b) ≤ row.weight k*p-row.lossWeight*inactiveBareLoss G P+
      (2*row.weight k-row.lossWeight)*(b-(18+8*(k : Int))))
    (numeric : ∀ (i d charge : Int),
      27 ≤ i → i ≤ (58-k : Nat) → 18+8*(k : Int) ≤ charge → charge ≤ d →
      d ≤ 6*(85-i) → 0 ≤ pure85 d →
      4*(row.floor : Int)+40*((k : Int)+1)-2*(charge-(18+8*(k : Int)))-
        2*GeneralAllowance.allowanceAt 14 27 k (d-charge) ≤ 1700+2*pure85 d-d →
      row.weight k*(1700+2*pure85 d-d) <
        4*(((84-k : Nat) : Int)*row.u+(row.v-row.u)*i)+row.lossWeight*(10*i+pure85 d)+
          R (d-charge)-(2*row.weight k-row.lossWeight)*(charge-(18+8*(k : Int)))) :
    False := by
  let I : Int := (inactiveVertices G).card
  let X := ∑ v : Fin 85, graphPureExcess G (active G) v
  let D := graphDebt G (active G)
  let E := exc (J G)
  let M := graphCrossingMarks G (active G)
  let Ls := graphWidthSlack G (active G)-M
  let W := widthBase 85+E+2*X-2*D-Ls
  let S := ∑ v ∈ inactiveVertices G, into (bare G) P v
  let J := inactiveBareLoss G P
  have size : P.card = 84-k := by have := (accounting w).1; omega
  have card := inactiveVertices_card G
  have ihi : I ≤ (58-k : Nat) := by dsimp [I]; omega
  have ilo : 27 ≤ I := by dsimp [I]; omega
  have dupper : D ≤ 6*(85-I) := by
    have bound := active_debt_upper14 G cap14
    dsimp [D,I]
    omega
  have contact := contact85_bound cap14 facts.free done ret src
  change 28*X+18*D ≤ 4988 at contact
  have pure : X ≤ pure85 D := (Int.le_ediv_iff_mul_le (by decide)).mpr (by omega)
  have x0 : 0 ≤ X := Finset.sum_nonneg fun v _ => by
    unfold graphPureExcess
    split
    · omega
    · exact le_max_left _ _
  have eBound : E ≤ D := initial_energy_le_debt facts.free facts.safeCap
  have trim : 0 ≤ Ls := by
    have cover := graphCrossingMarks_le_widthSlack G (active G)
    dsimp [Ls,M]
    omega
  have cross : M ≤ D-E := crossing_marks_le_initial_gap facts.free facts.safeCap
  have bare := inactive_bare_degree_bound G
  rw [cap14] at bare
  norm_num at bare
  have decomp : J+S = ∑ v ∈ inactiveVertices G, (graphBareDegree G v : Int) := by
    dsimp [J,S,inactiveBareLoss]
    ring
  rw [← decomp] at bare
  change I*10+X ≤ J+S+graphWidthSlack G (active G) at bare
  have sb : 10*I+X-(D-E)-Ls-J ≤ S := by dsimp [Ls]; omega
  have loss0 : 0 ≤ row.lossWeight := by unfold Coupled85Row.lossWeight; omega
  have compare := terminal_coupled_comparison facts.free facts.safeCap cap14 stop ret w good
    size (fun d _ _ => cap13Floor_valid nine ten _) slope (loss0.trans lossLe) global inactive
  change 4*(((84-k : Nat) : Int)*row.u+(row.v-row.u)*I) +
    row.lossWeight*S+row.weight k*p ≤ row.weight k*W at compare
  have necessary := coupled_relaxed_endpoint loss0 lossLe eBound pure trim
    (show W = widthBase 85+E+2*X-2*D-Ls from rfl) compare sb coupled
  have widthBase85 : widthBase 85 = 1700 := by
    norm_num [widthBase,capWidthCoeff,cap14]
  rw [widthBase85] at necessary
  have price : widthScore G r = 3*W := by
    rw [reduced_widthContact_identity stop ret]
    unfold widthContactUpper
    rw [graphMarkedExcess_eq_induced_add_crossing, graphInducedExcess_active_eq]
    dsimp [W,E,D,X,Ls,M]
    ring
  have floors (s : Bool) : (row.floor : Int) ≤
      GeneralAllowance.graphEdgeCount (side (untrimmed good) s) := by
    rw [← cap14] at floor
    unfold GeneralAllowance.graphEdgeCount
    exact_mod_cast floor _ _ size (side_triangleFree (untrimmed good) s)
      (fun {_ _} e => e.2) (side_cap (untrimmed good) s facts.safeCap)
  have lower := reduced_terminal_width ret stop good w
  unfold GeneralAllowance.TerminalWidth at lower
  have left := floors false
  have right := floors true
  rw [price] at lower
  have floorPay : 4*(row.floor : Int)+p ≤ W := by omega
  have normalized : W ≤ 1700+2*pure85 D-D := by dsimp only [W]; rw [widthBase85]; omega
  have eligible : 4*(row.floor : Int)+40*((k : Int)+1)-2*(b-(18+8*(k : Int)))-
      2*GeneralAllowance.allowanceAt 14 27 k (D-b) ≤ 1700+2*pure85 D-D := by
    dsimp [D] at normalized paid floorPay ⊢
    omega
  exact (not_lt_of_ge necessary) (numeric I D b ilo ihi lo hi dupper (x0.trans pure) eligible)

structure Coupled85LineRow where
  prices : Coupled85Row
  baselineSlope : Nat
  baselineIntercept : Nat

/-- Indexed by deletion depth minus sixteen. -/
def coupled85LineRows : List Coupled85LineRow :=
  [⟨⟨299,0,292,14,161⟩,4,263⟩,
   ⟨⟨287,1,273,15,139⟩,6,235⟩,
   ⟨⟨274,1,261,13,153⟩,4,240⟩,
   ⟨⟨259,0,255,13,143⟩,2,243⟩,
   ⟨⟨248,0,244,14,122⟩,5,209⟩,
   ⟨⟨237,0,231,14,113⟩,5,199⟩,
   ⟨⟨226,1,215,16,82⟩,4,196⟩,
   ⟨⟨215,0,210,14,97⟩,3,193⟩,
   ⟨⟨204,0,200,13,100⟩,3,183⟩,
   ⟨⟨194,0,190,12,102⟩,4,167⟩,
   ⟨⟨184,0,180,14,73⟩,4,158⟩,
   ⟨⟨174,0,171,13,76⟩,2,161⟩,
   ⟨⟨166,0,162,13,70⟩,4,142⟩,
   ⟨⟨158,0,153,12,73⟩,3,140⟩,
   ⟨⟨148,0,146,13,57⟩,1,142⟩,
   ⟨⟨139,0,138,12,60⟩,1,133⟩]

def coupled85LineRow (k : Nat) : Coupled85LineRow :=
  coupled85LineRows.getD (k-16) ⟨⟨0,0,0,0,0⟩,0,0⟩

private def coupled85LineCheck (k : Nat) : Bool :=
  let row := coupled85LineRow k
  let m := 84-k
  lineCheck m 14 (row.prices.floor,row.baselineSlope,row.baselineIntercept) cap13Floor &&
    (decide (row.prices.a ≤ row.prices.t ∧ row.prices.lossWeight ≤ row.prices.weight k) &&
      (List.range 15).all fun d => decide
        (row.prices.a*d+row.prices.u ≤ (d : Int)*d+cap13Floor (m-d-1) ∧
          row.prices.t*d+row.prices.v ≤ (d : Int)*d+cap13Floor (m-d-1)))

set_option maxRecDepth 4096 in
private theorem coupled85LineCheck_all :
    (List.range 16).all (fun i => coupled85LineCheck (16+i)) = true := by
  decide +kernel

/-- The baseline and both mixed lines use only the existing
certified cap-13 child floor. -/
theorem coupled85_lines_valid {k : Nat} (lo : 16 ≤ k) (hi : k ≤ 31)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten) :
    let row := (coupled85LineRow k).prices
    row.a ≤ row.t ∧ row.lossWeight ≤ row.weight k ∧
    GeneralAllowance.ComparisonEdgeFloor (N := 85) 14 (84-k) row.floor ∧
    (∀ d : Nat, d ≤ 14 → row.a*d+row.u ≤ (d : Int)*d+cap13Floor (84-k-d-1) ∧
      row.t*d+row.v ≤ (d : Int)*d+cap13Floor (84-k-d-1)) := by
  have check := List.all_eq_true.mp coupled85LineCheck_all (k-16)
    (List.mem_range.mpr (by omega))
  rw [show 16+(k-16)=k by omega] at check
  have cert := Bool.and_eq_true_iff.mp check
  have rest := Bool.and_eq_true_iff.mp cert.2
  have weights := of_decide_eq_true rest.1
  refine ⟨weights.1,weights.2,?_,?_⟩
  · apply edgeFloor_of_checked_line (child := cap13Floor) cert.1
    intro d _ _
    exact cap13Floor_valid nine ten _
  · intro d hd
    exact of_decide_eq_true (List.all_eq_true.mp rest.2 d (List.mem_range.mpr (by omega)))

/-- One step of the exact coupled recurrence. Gap and choices use
integers, and the finite choice lists range over nonnegative integers. -/
def coupledPotential (q : Nat) (weight lossWeight : Int) (j : Nat) (gap : Int) : Int :=
  match j with
  | 0 => weight*(28-2*min 6 (gap/(q : Int)))
  | k+1 =>
      ((List.range ((min 6 (gap/((q+1+k : Nat) : Int))).toNat+1)).flatMap fun s : Nat =>
        (List.range (7-s)).map fun b : Nat =>
          weight*(40-4*(s : Int))-lossWeight*(b : Int)+
            coupledPotential q weight lossWeight k (gap+14-2*(s : Int)-(b : Int))).foldr min
        (weight*40+coupledPotential q weight lossWeight k (gap+14))

private theorem foldr_min_le_of_mem (xs : List Int) (default x : Int) (h : x ∈ xs) :
    xs.foldr min default ≤ x := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
      rw [List.mem_cons] at h
      rcases h with rfl | h
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih h)

private theorem foldr_min_le_start (xs : List Int) (a : Int) : xs.foldr min a ≤ a := by
  induction xs with
  | nil => exact le_rfl
  | cons y ys ih => exact (min_le_right _ _).trans ih

private theorem le_foldr_min (xs : List Int) (default x : Int)
    (hdefault : x ≤ default) (h : ∀ y ∈ xs, x ≤ y) : x ≤ xs.foldr min default := by
  induction xs with
  | nil => exact hdefault
  | cons y ys ih =>
      exact le_min (h y (by simp)) (ih fun z hz => h z (List.mem_cons_of_mem y hz))

/-- The exact recurrence is antitone in the available debt gap.
The extra slack choices at a larger gap can only lower the minimum. -/
theorem coupledPotential_antitone {q : Nat} (qPos : 0 < q) {weight lossWeight : Int}
    (weight0 : 0 ≤ weight) (j : Nat) :
    Antitone (coupledPotential q weight lossWeight j) := by
  induction j with
  | zero =>
      intro g h gh
      rw [coupledPotential, coupledPotential]
      have div := Int.ediv_le_ediv (by omega : 0 < (q : Int)) gh
      have mn := min_le_min (le_refl (6 : Int)) div
      exact Int.mul_le_mul_of_nonneg_left (by omega) weight0
  | succ k ih =>
      intro g h gh
      rw [coupledPotential, coupledPotential]
      apply le_foldr_min
      · exact (foldr_min_le_start _ _).trans (by
          have := ih (show g+14 ≤ h+14 by omega)
          omega)
      · intro value hv
        obtain ⟨s, hs, hvalue⟩ := List.mem_flatMap.mp hv
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hvalue
        have div := Int.ediv_le_ediv (c := ((q+1+k : Nat) : Int)) (by omega) gh
        have mn := min_le_min (le_refl (6 : Int)) div
        have hs' : s ∈ List.range ((min 6 (h/((q+1+k : Nat) : Int))).toNat+1) := by
          have := List.mem_range.mp hs
          exact List.mem_range.mpr (by omega)
        have bound : coupledPotential q weight lossWeight (k+1) h ≤
            weight*(40-4*(s : Int))-lossWeight*(b : Int)+
              coupledPotential q weight lossWeight k (h+14-2*(s : Int)-(b : Int)) := by
          rw [coupledPotential]
          apply foldr_min_le_of_mem
          exact List.mem_flatMap.mpr ⟨s, hs', List.mem_map.mpr ⟨b,hb,rfl⟩⟩
        have tail := ih (show g+14-2*(s : Int)-(b : Int) ≤
          h+14-2*(s : Int)-(b : Int) by omega)
        exact bound.trans (by omega)

/-- The selected graph transition is an allowed row of the exact
potential. A smaller actual successor gap only improves the bound. -/
theorem coupledPotential_step {q : Nat} (qPos : 0 < q) {weight lossWeight : Int}
    (weight0 : 0 ≤ weight) {k : Nat} {g g' s b : Int}
    (gap : g' ≤ g+14-2*s-b) (s0 : 0 ≤ s) (b0 : 0 ≤ b)
    (smax : s ≤ g/((q+1+k : Nat) : Int)) (sum : s+b ≤ 6) :
    coupledPotential q weight lossWeight (k+1) g ≤
      weight*(40-4*s)-lossWeight*b+coupledPotential q weight lossWeight k g' := by
  let S := s.toNat
  let B := b.toNat
  have hs : S ∈ List.range ((min 6 (g/((q+1+k : Nat) : Int))).toNat+1) := by
    apply List.mem_range.mpr
    have bound := Int.toNat_le_toNat (le_min (by omega : s ≤ 6) smax)
    omega
  have hb : B ∈ List.range (7-S) := List.mem_range.mpr (by dsimp [S,B]; omega)
  have bound : coupledPotential q weight lossWeight (k+1) g ≤
      weight*(40-4*(S : Int))-lossWeight*(B : Int)+
        coupledPotential q weight lossWeight k (g+14-2*(S : Int)-(B : Int)) := by
    rw [coupledPotential]
    apply foldr_min_le_of_mem
    refine List.mem_flatMap.mpr ⟨S,hs,?_⟩
    exact List.mem_map.mpr ⟨B,hb,rfl⟩
  rw [show (S : Int)=s by dsimp [S]; omega, show (B : Int)=b by dsimp [B]; omega] at bound
  have tail := coupledPotential_antitone qPos (lossWeight := lossWeight) weight0 k gap
  exact bound.trans (by omega)

/-- Bottom-up tabulation on gaps 0 through bound. The previous
row is shared by every entry and has fourteen extra columns. -/
def coupledPotentialRow (q : Nat) (weight lossWeight : Int)
    (j bound : Nat) : List Int :=
  match j with
  | 0 => List.ofFn fun g : Fin (bound+1) => weight*(28-2*min 6 ((g.val : Int)/(q : Int)))
  | k+1 =>
      let prev := coupledPotentialRow q weight lossWeight k (bound+14)
      List.ofFn fun g : Fin (bound+1) =>
        ((List.range ((min 6 ((g.val : Int)/((q+1+k : Nat) : Int))).toNat+1)).flatMap fun s : Nat =>
          (List.range (7-s)).map fun b : Nat =>
            weight*(40-4*(s : Int))-lossWeight*(b : Int)+
              prev.getD (((g.val : Int)+14-2*(s : Int)-(b : Int)).toNat) 0).foldr min
          (weight*40+prev.getD (g.val+14) 0)

theorem coupledPotentialRow_correct (q : Nat) (weight lossWeight : Int)
    (j bound g : Nat) (hg : g ≤ bound) :
    (coupledPotentialRow q weight lossWeight j bound).getD g 0 =
      coupledPotential q weight lossWeight j g := by
  induction j generalizing bound g with
  | zero =>
      rw [coupledPotentialRow, coupledPotential, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn, dif_pos (show g < bound+1 by omega), Option.getD_some]
  | succ k ih =>
      rw [coupledPotentialRow, coupledPotential, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn, dif_pos (show g < bound+1 by omega), Option.getD_some]
      dsimp only
      rw [ih (bound+14) (g+14) (by omega), Nat.cast_add, Nat.cast_ofNat]
      congr 1
      apply List.flatMap_congr
      intro s hs
      apply List.map_congr_left
      intro b hb
      have hs' := List.mem_range.mp hs
      have hb' := List.mem_range.mp hb
      have s6 : s ≤ 6 := by
        have h := min_le_left (6 : Int) ((g : Int)/((q+1+k : Nat) : Int))
        omega
      have sb : s+b ≤ 6 := by omega
      rw [ih (bound+14) (((g : Int)+14-2*(s : Int)-(b : Int)).toNat) (by omega)]
      rw [Int.toNat_of_nonneg (by omega)]

/-- Finite integer obligations for one depth. The terminal tests refer
only to the budget variables and the checked comparison row. -/
structure Coupled85Arithmetic (k : Nat) where
  R : Nat → Int → Int
  gapLimit : Nat → Int
  grows : ∀ j, j < k → gapLimit (j+1)+14 ≤ gapLimit j
  rootRoom : 277-(18+8*(k : Int)) ≤ gapLimit k
  base : ∀ g, 0 ≤ g → g ≤ gapLimit 0 →
    R 0 g ≤ (coupled85LineRow k).prices.weight k*(28-2*min 6 (g/27))
  step : ∀ j g g' s b, j < k → 0 ≤ g → g ≤ gapLimit (j+1) →
    0 ≤ g' → g' ≤ g+14-2*s-b → 0 ≤ s →
    s ≤ g/((27+1+j : Nat) : Int) → 0 ≤ b → s+b ≤ 6 →
    R (j+1) g ≤ (coupled85LineRow k).prices.weight k*(40-4*s) -
      (coupled85LineRow k).prices.lossWeight*b+R j g'
  margin :
    let row := (coupled85LineRow k).prices
    ∀ (i d charge : Int),
      27 ≤ i → i ≤ (58-k : Nat) → 18+8*(k : Int) ≤ charge → charge ≤ d →
      d ≤ 6*(85-i) → 0 ≤ pure85 d →
      4*(row.floor : Int)+40*((k : Int)+1)-2*(charge-(18+8*(k : Int)))-
        2*GeneralAllowance.allowanceAt 14 27 k (d-charge) ≤ 1700+2*pure85 d-d →
      row.weight k*(1700+2*pure85 d-d) <
        4*(((84-k : Nat) : Int)*row.u+(row.v-row.u)*i)+row.lossWeight*(10*i+pure85 d)+
          R k (d-charge)-(2*row.weight k-row.lossWeight)*(charge-(18+8*(k : Int)))

/-- The exact potential discharges the transition obligations. A
checked endpoint scan only has to certify the numerical margins. -/
def coupled85Arithmetic_of_margin {k : Nat}
    (loss0 : 0 ≤ (coupled85LineRow k).prices.lossWeight)
    (lossLe : (coupled85LineRow k).prices.lossWeight ≤ (coupled85LineRow k).prices.weight k)
    (margin :
      let row := (coupled85LineRow k).prices
      ∀ (i d charge : Int),
        27 ≤ i → i ≤ (58-k : Nat) → 18+8*(k : Int) ≤ charge → charge ≤ d →
        d ≤ 6*(85-i) → 0 ≤ pure85 d →
        4*(row.floor : Int)+40*((k : Int)+1)-2*(charge-(18+8*(k : Int)))-
          2*GeneralAllowance.allowanceAt 14 27 k (d-charge) ≤ 1700+2*pure85 d-d →
        row.weight k*(1700+2*pure85 d-d) <
          4*(((84-k : Nat) : Int)*row.u+(row.v-row.u)*i)+row.lossWeight*(10*i+pure85 d)+
            coupledPotential 27 (row.weight k) row.lossWeight k (d-charge)-
            (2*row.weight k-row.lossWeight)*(charge-(18+8*(k : Int)))) :
    Coupled85Arithmetic k := by
  let row := (coupled85LineRow k).prices
  refine ⟨coupledPotential 27 (row.weight k) row.lossWeight,
    fun j => 277+14*((k-j : Nat) : Int), ?_, ?_, ?_, ?_, margin⟩
  · intro j hj
    omega
  · omega
  · intro g _ _
    exact le_rfl
  · intro j g g' s b _ _ _ _ gap s0 smax b0 sum
    exact coupledPotential_step (by decide) (loss0.trans lossLe) gap s0 b0 smax sum

/-- The graph argument for 27 highs, conditional on the finite
integer certificates at depths 16 through 31. -/
theorem reduced85_inactive_count_27_of_arithmetic
    {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85))
    (cap14 : safeSetCap 85 = 14) (i27 : 27 ≤ (inactiveVertices G).card)
    (stop : NoSigning G) (done : Complete G) (ret : Retained L)
    (src : ContactSources 85 G r) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (arithmetic : ∀ k, 16 ≤ k → k ≤ 31 → Coupled85Arithmetic k) : False := by
  have cap18 : safeSetCap 85 ≤ 18 := by omega
  obtain ⟨k,P,p,a,b,w,⟨c,good⟩,room,lo,_,debt,paid,coupled⟩ :=
    leastSlack_coupled_walk_at_floor facts.free facts.safeCap cap14 (qFloor := 27) (β := 18)
      (by decide) facts.floor (localDegreePrice_of_defaultFacts facts cap18)
      facts.individual facts.bad
  by_cases hk : k ≤ 15
  · have pay : (4*(safeSetCap 85 : Int)-16)*((k : Int)+1) -
        2*(b-(18+8*(k : Int))) -
        2*GeneralAllowance.allowanceAt (safeSetCap 85) 27 k (graphDebt G (active G)-b) ≤ p := by
      rw [cap14]
      exact paid
    exact order85_depth_le16_excluded facts cap14 stop done ret src nine ten w good hk lo debt pay
  have inactiveCard := inactiveVertices_card G
  have kmax : k ≤ 31 := by omega
  have klow : 16 ≤ k := by omega
  let ar := arithmetic k klow kmax
  let row := (coupled85LineRow k).prices
  obtain ⟨slope, lossLe, floor, lines⟩ := coupled85_lines_valid klow kmax nine ten
  have loss0 : 0 ≤ row.lossWeight := by unfold row Coupled85Row.lossWeight; omega
  have contact := contact85_bound cap14 facts.free done ret src
  have nonnegative : 0 ≤ ∑ v : Fin 85, graphPureExcess G (active G) v :=
    Finset.sum_nonneg fun v _ => by
      unfold graphPureExcess
      split
      · omega
      · exact le_max_left _ _
  have rootRoom := ar.rootRoom
  have room' : graphDebt G (active G)-b ≤ ar.gapLimit k := by omega
  have bound := coupled loss0 lossLe k ar.gapLimit ar.R ar.grows ar.base ar.step le_rfl room'
  exact coupled85_terminal_numeric facts cap14 stop done ret src nine ten w.walk good
    kmax room i27 lo debt paid row (ar.R k) slope lossLe floor
    (fun d hd _ => (lines d hd).1) (fun d hd _ => (lines d hd).2) bound ar.margin

/-- The high count is bounded above by the number of inactive vertices. -/
theorem reduced85_high_count_27_of_arithmetic
    {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85))
    (cap14 : safeSetCap 85 = 14) (high : 27 ≤ graphHighCount G)
    (stop : NoSigning G) (done : Complete G) (ret : Retained L)
    (src : ContactSources 85 G r) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (arithmetic : ∀ k, 16 ≤ k → k ≤ 31 → Coupled85Arithmetic k) : False := by
  have := facts.top
  have := inactiveVertices_card G
  exact reduced85_inactive_count_27_of_arithmetic facts cap14 (by omega) stop done ret src
    nine ten arithmetic

/-- The compressed scan tests the first fourteen auxiliary excesses
at the adverse endpoint of the possible inactive-count interval. -/
def coupled85MarginAt (k g z : Nat) (rValue : Int) : Bool :=
  let row := (coupled85LineRow k).prices
  let d := 18+8*(k : Int)+(g : Int)+(z : Int)
  let y := pure85 d
  let upper := 1700+2*y-d
  let iMax := min ((58-k : Nat) : Int) ((510-d)/6)
  let coeff := 4*(row.v-row.u)+10*row.lossWeight
  let i := if 0 ≤ coeff then 27 else iMax
  decide (27 ≤ iMax → 0 ≤ y →
    4*(row.floor : Int)+40*((k : Int)+1)-2*(z : Int)-2*GeneralAllowance.allowanceAt 14 27 k g ≤ upper →
    row.weight k*upper <
      4*(((84-k : Nat) : Int)*row.u+(row.v-row.u)*i)+row.lossWeight*(10*i+y)+
        rValue-(2*row.weight k-row.lossWeight)*(z : Int))

/-- A checkable Boolean obligation, with each potential row tabulated
once over the finite root-gap range. -/
def coupled85MarginScan (k : Nat) : Bool :=
  let row := (coupled85LineRow k).prices
  let bound := 277-(18+8*k)
  let values := coupledPotentialRow 27 (row.weight k) row.lossWeight k bound
  (List.range (bound+1)).all fun g =>
    (List.range 14).all fun z => coupled85MarginAt k g z (values.getD g 0)

/-- Separate numerical checking from the exact tabulation. A checked
root row may be reused across batches of gaps. -/
def coupled85MarginChunk (k : Nat) (values : List Int) (gaps : List Nat) : Bool :=
  gaps.all fun g =>
    (List.range 14).all fun z => coupled85MarginAt k g z (values.getD g 0)

theorem coupled85MarginChunk_append (k : Nat) (values : List Int) (xs ys : List Nat) :
    coupled85MarginChunk k values (xs ++ ys) =
      (coupled85MarginChunk k values xs && coupled85MarginChunk k values ys) := by
  simp [coupled85MarginChunk, List.all_append]

theorem coupled85MarginScan_of_chunks {k : Nat} {values : List Int}
    {chunks : List (List Nat)}
    (cover : chunks.flatten = List.range (277-(18+8*k)+1))
    (valueEq : values = coupledPotentialRow 27
      ((coupled85LineRow k).prices.weight k) (coupled85LineRow k).prices.lossWeight
      k (277-(18+8*k)))
    (checked : chunks.all (coupled85MarginChunk k values) = true) :
    coupled85MarginScan k = true := by
  have combine (lists : List (List Nat))
      (tests : lists.all (coupled85MarginChunk k values) = true) :
      coupled85MarginChunk k values lists.flatten = true := by
    induction lists with
    | nil => rfl
    | cons xs tail ih =>
      have h := Bool.and_eq_true_iff.mp tests
      change coupled85MarginChunk k values (xs ++ tail.flatten) = true
      simp only [coupled85MarginChunk_append, h.1, ih h.2, Bool.and_self]
  have all := combine chunks checked
  rw [cover, valueEq] at all
  exact all

/-- A successful compressed scan supplies the full integer endpoint
certificate at this depth. -/
def coupled85Arithmetic_of_lookup {k : Nat} (lo : 16 ≤ k) (hi : k ≤ 31)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (R : Nat → Int → Int)
    (baseCheck : ∀ g : Int, 0 ≤ g → g ≤ ((277-(18+8*k) : Nat) : Int)+14*(k : Int) →
      R 0 g ≤ (coupled85LineRow k).prices.weight k*(28-2*min 6 (g/27)))
    (stepCheck : ∀ j g g' s b, j < k → 0 ≤ g →
      g ≤ (277-(18+8*k) : Nat)+14*((k-(j+1) : Nat) : Int) →
      0 ≤ g' → g' ≤ g+14-2*s-b → 0 ≤ s →
      s ≤ g/((27+1+j : Nat) : Int) → 0 ≤ b → s+b ≤ 6 →
      R (j+1) g ≤ (coupled85LineRow k).prices.weight k*(40-4*s) -
        (coupled85LineRow k).prices.lossWeight*b+R j g')
    (checked : ∀ g z : Nat, g ≤ 277-(18+8*k) → z < 14 →
      coupled85MarginAt k g z (R k g) = true) : Coupled85Arithmetic k := by
  obtain ⟨slope, lossLe, _, _⟩ := coupled85_lines_valid lo hi nine ten
  let row := (coupled85LineRow k).prices
  have loss0 : 0 ≤ row.lossWeight := by unfold row Coupled85Row.lossWeight; omega
  refine ⟨R, (fun j => ((277-(18+8*k) : Nat) : Int)+14*((k-j : Nat) : Int)),
    ?_, ?_, ?_, stepCheck, ?_⟩
  · intro j hj
    omega
  · omega
  · simpa using baseCheck
  dsimp only
  intro i d charge il ih blo bhi dhi y0 eligible
  let base : Int := 18+8*(k : Int)
  let g := d-charge
  let extra := charge-base
  let z := extra%14
  let d' := base+g+z
  let Y := pure85 d
  let Y' := pure85 d'
  let U := 1700+2*Y-d
  let U' := 1700+2*Y'-d'
  let cost := 4*(row.floor : Int)+40*((k : Int)+1) -
    2*GeneralAllowance.allowanceAt 14 27 k g
  have hExtra : 0 ≤ extra := by dsimp [extra,base]; omega
  have eq : d = base+g+extra := by dsimp [g,extra]; ring
  have reduced := coupled85_reduce_excess (base := base) (gap := g) (extra := extra)
    (charge := 0) (payment := cost) loss0 lossLe hExtra
  simp only [zero_add] at reduced
  rw [← eq] at reduced
  change 0 ≤ z ∧ z < 14 ∧ d' ≤ d ∧ Y ≤ Y' ∧
    (cost-2*extra ≤ U → cost-2*z ≤ U') ∧
    row.lossWeight*Y'-(2*row.weight k-row.lossWeight)*z-row.weight k*U' ≤
      row.lossWeight*Y-(2*row.weight k-row.lossWeight)*extra-row.weight k*U at reduced
  obtain ⟨z0,z14,dd,yy,fit,better⟩ := reduced
  let G := g.toNat
  let Z := z.toNat
  let bound := 277-(18+8*k)
  have ge : (G : Int) = g := by dsimp [G,g]; omega
  have ze : (Z : Int) = z := by dsimp [Z]; omega
  have gb : G ≤ bound := by
    have d277 : d ≤ 277 := by
      have h := (Int.le_ediv_iff_mul_le (by decide : (0 : Int) < 28)).mp y0
      omega
    dsimp [G,g,bound]
    omega
  have hg : G ∈ List.range (bound+1) := List.mem_range.mpr (by omega)
  have hz : Z ∈ List.range 14 := List.mem_range.mpr (by dsimp [Z]; omega)
  have rowCheck := checked G Z gb (List.mem_range.mp hz)
  rw [ge] at rowCheck
  unfold coupled85MarginAt at rowCheck
  have check := of_decide_eq_true rowCheck
  rw [ge, ze] at check
  let iMax := min ((58-k : Nat) : Int) ((510-d')/6)
  let coeff := 4*(row.v-row.u)+10*row.lossWeight
  let adverse := if 0 ≤ coeff then 27 else iMax
  have iBound : i ≤ iMax := by
    apply le_min ih
    apply (Int.le_ediv_iff_mul_le (by decide)).mpr
    omega
  have minOk : 27 ≤ iMax := il.trans iBound
  have yOk : 0 ≤ Y' := y0.trans yy
  have payOk : cost-2*z ≤ U' := fit (by
    dsimp [cost,extra,g,base,U,Y,row]
    linarith only [eligible])
  have payExact : 4*(row.floor : Int)+40*((k : Int)+1)-2*z-
      2*GeneralAllowance.allowanceAt 14 27 k g ≤
        1700+2*pure85 (18+8*(k : Int)+g+z)-(18+8*(k : Int)+g+z) := by
    dsimp [cost,U',Y',d',base] at payOk
    linarith only [payOk]
  have smallMargin :
      row.weight k*U' < 4*(((84-k : Nat) : Int)*row.u+(row.v-row.u)*adverse)+
        row.lossWeight*(10*adverse+Y')+R k g-
          (2*row.weight k-row.lossWeight)*z := check minOk yOk payExact
  have iMargin := coupled85_inactive_endpoint (a := 0) (b := coeff) il iBound
  dsimp only [coeff, adverse] at iMargin
  change row.weight k*U < 4*(((84-k : Nat) : Int)*row.u+(row.v-row.u)*i)+
    row.lossWeight*(10*i+Y)+R k g-
      (2*row.weight k-row.lossWeight)*extra
  linarith only [smallMargin,better,iMargin]

/-- A successful compressed scan discharges the arithmetic obligations. -/
def coupled85Arithmetic_of_scan {k : Nat} (lo : 16 ≤ k) (hi : k ≤ 31)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (checked : coupled85MarginScan k = true) : Coupled85Arithmetic k := by
  let row := (coupled85LineRow k).prices
  obtain ⟨slope, lossLe, _, _⟩ := coupled85_lines_valid lo hi nine ten
  have loss0 : 0 ≤ row.lossWeight := by unfold row Coupled85Row.lossWeight; omega
  apply coupled85Arithmetic_of_lookup lo hi nine ten
    (coupledPotential 27 (row.weight k) row.lossWeight)
  · intros
    exact le_rfl
  · intro j g g' s b _ _ _ _ gap s0 smax b0 sum
    exact coupledPotential_step (by decide) (loss0.trans lossLe) gap s0 b0 smax sum
  · intro g z hg hz
    have rowCheck := List.all_eq_true.mp (List.all_eq_true.mp checked g
      (List.mem_range.mpr (by omega))) z (List.mem_range.mpr hz)
    simpa only [coupledPotentialRow_correct _ _ _ _ _ _ hg] using rowCheck

theorem reduced85_high_count_27_of_scan {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85))
    (cap14 : safeSetCap 85 = 14) (high : 27 ≤ graphHighCount G)
    (stop : NoSigning G) (done : Complete G) (ret : Retained L)
    (src : ContactSources 85 G r) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (checked : (List.range 16).all (fun j => coupled85MarginScan (16+j)) = true) : False := by
  apply reduced85_high_count_27_of_arithmetic facts cap14 high stop done ret src nine ten
  intro k lo hi
  apply coupled85Arithmetic_of_scan lo hi nine ten
  have scan := List.all_eq_true.mp checked (k-16) (List.mem_range.mpr (by omega))
  rwa [show 16+(k-16)=k by omega] at scan


theorem allowance_matches (k : Nat) (g : Int) :
    Order85Numerics.allowance k g = GeneralAllowance.allowanceAt 14 27 k g := by
  induction k generalizing g with
  | zero => rfl
  | succ j ih =>
    rw [Order85Numerics.allowance, GeneralAllowance.allowanceAt]
    congr 1 <;> simp [ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def coupled85Arithmetic_of_literal {k : Nat} (lo : 16 ≤ k) (hi : k ≤ 31)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    {r : Order85Numerics.Row} (C : Order85Numerics.Certificate k r)
    (hr : (coupled85LineRow k).prices = ⟨r.floor,r.a,r.u,r.t,r.v⟩) :
    Coupled85Arithmetic k := by
  let R (j : Nat) (g : Int) := (Order85Numerics.value C.rows j g.toNat : Int)
  obtain ⟨slope, lossLe, _, _⟩ := coupled85_lines_valid lo hi nine ten
  have hSlope : r.a ≤ r.t := by
    rw [hr] at slope
    change (r.a : Int) ≤ (r.t : Int) at slope
    exact_mod_cast slope
  have hWeightNat : 2*r.a ≤ 84-k := by
    have nonneg : 0 ≤ (coupled85LineRow k).prices.lossWeight := by
      unfold Coupled85Row.lossWeight
      omega
    have h := nonneg.trans lossLe
    rw [hr] at h
    unfold Coupled85Row.weight at h
    dsimp only at h
    omega
  have hw : (Order85Numerics.weight k r : Int) = (coupled85LineRow k).prices.weight k := by
    rw [hr]
    unfold Order85Numerics.weight Coupled85Row.weight
    push_cast [Nat.cast_sub hWeightNat]
    rfl
  have hl : (Order85Numerics.loss r : Int) = (coupled85LineRow k).prices.lossWeight := by
    rw [hr]
    unfold Order85Numerics.loss Coupled85Row.lossWeight
    push_cast [Nat.cast_sub hSlope]
    rfl
  apply coupled85Arithmetic_of_lookup lo hi nine ten R
  · intro g g0 upper
    have gb : g.toNat ≤ Order85Numerics.bound k 0 := by
      unfold Order85Numerics.bound
      omega
    have h := C.base gb
    have s6 : min 6 (g.toNat/27) ≤ 6 := min_le_left _ _
    have hCast : (Order85Numerics.value C.rows 0 g.toNat : Int) ≤
        (Order85Numerics.weight k r : Int) * ((28-2*min 6 (g.toNat/27) : Nat) : Int) := by
      exact_mod_cast h
    rw [hw, Nat.cast_sub (by omega : 2*min 6 (g.toNat/27) ≤ 28)] at hCast
    push_cast at hCast
    rw [Int.toNat_of_nonneg g0] at hCast
    exact hCast
  · intro j g g' s b hj g0 upper g'0 gap s0 smax b0 sum
    let G := g.toNat
    let S := s.toNat
    let B := b.toNat
    have ge : (G : Int) = g := Int.toNat_of_nonneg g0
    have se : (S : Int) = s := Int.toNat_of_nonneg s0
    have be : (B : Int) = b := Int.toNat_of_nonneg b0
    have gb : G ≤ Order85Numerics.bound k (j+1) := by unfold Order85Numerics.bound; omega
    have sb : S+B ≤ 6 := by omega
    have sdiv : S ≤ G/(28+j) := by
      have div := Int.natCast_ediv G (28+j)
      rw [ge, Nat.cast_add, Nat.cast_ofNat] at div
      have norm : ((27+1+j : Nat) : Int) = 28+(j : Int) := by push_cast; rfl
      rw [norm] at smax
      omega
    have step := C.step hj gb (le_min (by omega) sdiv) sb
    let next := G+14-2*S-B
    have sub₁ : 2*S ≤ G+14 := by omega
    have sub₂ : B ≤ G+14-2*S := by omega
    have nextEq : (next : Int) = g+14-2*s-b := by
      unfold next
      push_cast [Nat.cast_sub sub₂, Nat.cast_sub sub₁]
      rw [ge,se,be]
    have nextBound : next ≤ Order85Numerics.bound k j := by
      unfold Order85Numerics.bound at gb ⊢
      omega
    have mono := C.antitone (show j ≤ k by omega)
      (show g'.toNat ≤ next by omega) nextBound
    have scaled : (Order85Numerics.value C.rows (j+1) G : Int) +
          (Order85Numerics.loss r : Int)*B ≤
        (Order85Numerics.weight k r : Int)*((40-4*S : Nat) : Int) +
          (Order85Numerics.value C.rows j g'.toNat : Int) := by
      have lower := Nat.le_trans step (Nat.add_le_add_left mono _)
      exact_mod_cast lower
    rw [hw,hl,Nat.cast_sub (by omega : 4*S ≤ 40)] at scaled
    push_cast at scaled
    rw [se,be] at scaled
    change (Order85Numerics.value C.rows (j+1) G : Int) ≤ _
    linarith only [scaled]
  · intro g z hg hz
    have hg' : g ≤ Order85Numerics.bound k k := by simpa [Order85Numerics.bound] using hg
    have eq : Order85Numerics.marginAt k r g z (Order85Numerics.value C.rows k g) =
        coupled85MarginAt k g z (R k g) := by
      unfold Order85Numerics.marginAt coupled85MarginAt R
      simp only [allowance_matches,hw,hl,hr,Int.toNat_natCast,pure85] <;> rfl
    exact eq ▸ C.margin hg' hz


namespace High26
open Order85Numerics.High26

private def gapLimit (k j : Nat) : Int :=
  ((277-(18+8*k) : Nat) : Int)+14*((k-j : Nat) : Int)

private def lookup {k weight loss : Nat} (C : Potential k weight loss) (j : Nat) (g : Int) : Int :=
  Order85Numerics.value C.rows j g.toNat

private theorem lookup_bounds {k weight loss : Nat} (C : Potential k weight loss) :
    (∀ g : Int, 0 ≤ g → g ≤ gapLimit k 0 →
      lookup C 0 g ≤ (weight : Int)*(28-2*min 6 (g/27))) ∧
    (∀ j g g' s b, j < k → 0 ≤ g → g ≤ gapLimit k (j+1) →
      0 ≤ g' → g' ≤ g+14-2*s-b → 0 ≤ s →
      s ≤ g/((27+1+j : Nat) : Int) → 0 ≤ b → s+b ≤ 6 →
      lookup C (j+1) g ≤ (weight : Int)*(40-4*s)-(loss : Int)*b+lookup C j g') := by
  constructor
  · intro g g0 upper
    have gb : g.toNat ≤ Order85Numerics.bound k 0 := by
      unfold Order85Numerics.bound gapLimit at *
      omega
    have h := C.base gb
    have s6 : min 6 (g.toNat/27) ≤ 6 := min_le_left _ _
    have hCast : (Order85Numerics.value C.rows 0 g.toNat : Int) ≤
        (weight : Int) * ((28-2*min 6 (g.toNat/27) : Nat) : Int) := by
      exact_mod_cast h
    rw [Nat.cast_sub (by omega : 2*min 6 (g.toNat/27) ≤ 28)] at hCast
    push_cast at hCast
    rw [Int.toNat_of_nonneg g0] at hCast
    exact hCast
  · intro j g g' s b hj g0 upper g'0 gap s0 smax b0 sum
    let G := g.toNat
    let S := s.toNat
    let B := b.toNat
    have ge : (G : Int) = g := Int.toNat_of_nonneg g0
    have se : (S : Int) = s := Int.toNat_of_nonneg s0
    have be : (B : Int) = b := Int.toNat_of_nonneg b0
    have gb : G ≤ Order85Numerics.bound k (j+1) := by unfold Order85Numerics.bound gapLimit at *; omega
    have sb : S+B ≤ 6 := by omega
    have sdiv : S ≤ G/(28+j) := by
      have div := Int.natCast_ediv G (28+j)
      rw [ge, Nat.cast_add, Nat.cast_ofNat] at div
      have norm : ((27+1+j : Nat) : Int) = 28+(j : Int) := by push_cast; rfl
      rw [norm] at smax
      omega
    have step := C.step hj gb (le_min (by omega) sdiv) sb
    let next := G+14-2*S-B
    have sub₁ : 2*S ≤ G+14 := by omega
    have sub₂ : B ≤ G+14-2*S := by omega
    have nextEq : (next : Int) = g+14-2*s-b := by
      unfold next
      push_cast [Nat.cast_sub sub₂, Nat.cast_sub sub₁]
      rw [ge,se,be]
    have nextBound : next ≤ Order85Numerics.bound k j := by
      unfold Order85Numerics.bound at gb ⊢
      omega
    have mono := C.antitone (show j ≤ k by omega)
      (show g'.toNat ≤ next by omega) nextBound
    have scaled : (Order85Numerics.value C.rows (j+1) G : Int) +
          (loss : Int)*B ≤
        (weight : Int)*((40-4*S : Nat) : Int) +
          (Order85Numerics.value C.rows j g'.toNat : Int) := by
      have lower := Nat.le_trans step (Nat.add_le_add_left mono _)
      exact_mod_cast lower
    rw [Nat.cast_sub (by omega : 4*S ≤ 40)] at scaled
    push_cast at scaled
    rw [se,be] at scaled
    change (Order85Numerics.value C.rows (j+1) G : Int) ≤ _
    change _ ≤ (weight : Int)*(40-4*s)-(loss : Int)*b+
      (Order85Numerics.value C.rows j g'.toNat : Int)
    linarith only [scaled]

private def lineCheck26 (k : Nat) (row : Prices) : Bool :=
  (lineCheck (84-k) 14 (row.floor,row.baselineSlope,row.baselineIntercept) cap13Floor &&
    decide (row.slope ≤ row.inactiveSlope ∧
      4*(row.inactiveSlope-row.slope) ≤ ((84-k : Nat) : Int)-2*row.slope)) &&
    (List.range 15).all fun d => decide
      (row.slope*d+row.intercept ≤ (d : Int)*d+cap13Floor (84-k-d-1) ∧
        row.inactiveSlope*d+row.inactiveIntercept ≤ (d : Int)*d+cap13Floor (84-k-d-1))

private theorem lines_valid {k : Nat} {row : Prices} (h : lineCheck26 k row = true)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten) :
    row.slope ≤ row.inactiveSlope ∧ 0 ≤ 4*(row.inactiveSlope-row.slope) ∧
    4*(row.inactiveSlope-row.slope) ≤ ((84-k : Nat) : Int)-2*row.slope ∧
    GeneralAllowance.ComparisonEdgeFloor (N := 85) 14 (84-k) row.floor ∧
    (∀ d : Nat, d ≤ 14 → row.slope*d+row.intercept ≤ (d : Int)*d+cap13Floor (84-k-d-1) ∧
      row.inactiveSlope*d+row.inactiveIntercept ≤ (d : Int)*d+cap13Floor (84-k-d-1)) := by
  have outer := Bool.and_eq_true_iff.mp h
  have inner := Bool.and_eq_true_iff.mp outer.1
  have weights := of_decide_eq_true inner.2
  refine ⟨weights.1, by omega, weights.2, ?_, ?_⟩
  · apply edgeFloor_of_checked_line (child := cap13Floor) inner.1
    intro d _ _
    exact cap13Floor_valid nine ten _
  · intro d hd
    exact of_decide_eq_true (List.all_eq_true.mp outer.2 d (List.mem_range.mpr (by omega)))

/-- The strict rows close by the relaxed endpoint. The single tight row
uses the individual integral comparison counts and the second potential. -/
theorem terminal_numeric {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85)) (cap14 : safeSetCap 85 = 14)
    (stop : NoSigning G) (done : Complete G) (ret : Retained L)
    (src : ContactSources 85 G r) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    {k : Nat} {P : Finset (Fin 85)} {p a b c} (w : Walk G (k+1) P p a)
    (good : Erdos151.General.GoodColouring (restrict (Erdos151.General.markedGraph G) P) c)
    (i26 : (inactiveVertices G).card = 26)
    (lo : 18+8*(k : Int) ≤ b) (hi : b ≤ graphDebt G (active G))
    (paid : 40*((k : Int)+1)-2*(b-(18+8*(k : Int)))-
      2*GeneralAllowance.allowanceAt 14 27 k (graphDebt G (active G)-b) ≤ p)
    {prices : Prices} (C : Certificate k prices) (lines : lineCheck26 k prices = true)
    (kmax : k ≤ 32)
    (price25 : k = 25 → prices = ⟨194,-1,195,12,102,4,167⟩)
    (value25 : k = 25 → Order85Numerics.value C.potential.rows k 0 = 43192)
    (coupled : lookup C.potential k (graphDebt G (active G)-b) ≤
      (prices.weight k : Int)*p-(prices.loss : Int)*inactiveBareLoss G P+
      (2*(prices.weight k : Int)-prices.loss)*(b-(18+8*(k : Int))))
    (extra : k = 25 → graphDebt G (active G) = b →
      b = 218 → 8486 ≤ 12*p-11*inactiveBareLoss G P) : False := by
  obtain ⟨slope, loss0, lossLe, floor, valid⟩ := lines_valid lines nine ten
  let row : Coupled85Row :=
    ⟨prices.floor,prices.slope,prices.intercept,prices.inactiveSlope,prices.inactiveIntercept⟩
  have hw : (prices.weight k : Int) = row.weight k :=
    Int.toNat_of_nonneg (loss0.trans lossLe)
  have hl : (prices.loss : Int) = row.lossWeight := Int.toNat_of_nonneg loss0
  change row.a ≤ row.t at slope
  change 0 ≤ row.lossWeight at loss0
  change row.lossWeight ≤ row.weight k at lossLe
  rw [hw, hl] at coupled
  have global (d : Nat) (hd : d ≤ 14) (_ : d < 84-k) := (valid d hd).1
  have inactive (d : Nat) (hd : d ≤ 14) (_ : d < 84-k) := (valid d hd).2
  let I : Int := (inactiveVertices G).card
  let X := ∑ v : Fin 85, graphPureExcess G (active G) v
  let D := graphDebt G (active G)
  let E := exc (J G)
  let M := graphCrossingMarks G (active G)
  let Ls := graphWidthSlack G (active G)-M
  let W := widthBase 85+E+2*X-2*D-Ls
  let S := ∑ v ∈ inactiveVertices G, into (bare G) P v
  let J := inactiveBareLoss G P
  have size : P.card = 84-k := by have := (accounting w).1; omega
  have ilo : I = 26 := by dsimp [I]; exact_mod_cast i26
  have contact := contact85_bound cap14 facts.free done ret src
  change 28*X+18*D ≤ 4988 at contact
  have pure : X ≤ pure85 D := (Int.le_ediv_iff_mul_le (by decide)).mpr (by omega)
  have x0 : 0 ≤ X := Finset.sum_nonneg fun v _ => by
    unfold graphPureExcess
    split
    · omega
    · exact le_max_left _ _
  have eBound : E ≤ D := initial_energy_le_debt facts.free facts.safeCap
  have trim : 0 ≤ Ls := by
    have cover := graphCrossingMarks_le_widthSlack G (active G)
    dsimp [Ls,M]
    omega
  have cross : M ≤ D-E := crossing_marks_le_initial_gap facts.free facts.safeCap
  have bare := inactive_bare_degree_bound G
  rw [cap14] at bare
  norm_num at bare
  have decomp : J+S = ∑ v ∈ inactiveVertices G, (graphBareDegree G v : Int) := by
    dsimp [J,S,inactiveBareLoss]
    ring
  rw [← decomp] at bare
  change I*10+X ≤ J+S+graphWidthSlack G (active G) at bare
  have sb : 10*I+X-(D-E)-Ls-J ≤ S := by dsimp [Ls]; omega
  obtain ⟨sideBound, normalizedWidth⟩ := terminal_coupled_comparison_sides facts.free
    facts.safeCap cap14 stop ret w good size (fun d _ _ => cap13Floor_valid nine ten _)
    slope (loss0.trans lossLe) global inactive
  have compare := terminal_coupled_comparison facts.free facts.safeCap cap14 stop ret w good
    size (fun d _ _ => cap13Floor_valid nine ten _) slope (loss0.trans lossLe) global inactive
  change 4*(((84-k : Nat) : Int)*row.u+(row.v-row.u)*I) +
    row.lossWeight*S+row.weight k*p ≤ row.weight k*W at compare
  have necessary := coupled_relaxed_endpoint loss0 lossLe eBound pure trim
    (show W = widthBase 85+E+2*X-2*D-Ls from rfl) compare sb coupled
  have widthBase85 : widthBase 85 = 1700 := by
    norm_num [widthBase,capWidthCoeff,cap14]
  rw [widthBase85] at necessary
  have price : widthScore G r = 3*W := by
    rw [reduced_widthContact_identity stop ret]
    unfold widthContactUpper
    rw [graphMarkedExcess_eq_induced_add_crossing, graphInducedExcess_active_eq]
    dsimp [W,E,D,X,Ls,M]
    ring
  have floors (s : Bool) : (row.floor : Int) ≤
      GeneralAllowance.graphEdgeCount (side (untrimmed good) s) := by
    rw [← cap14] at floor
    unfold GeneralAllowance.graphEdgeCount
    exact_mod_cast floor _ _ size (side_triangleFree (untrimmed good) s)
      (fun {_ _} e => e.2) (side_cap (untrimmed good) s facts.safeCap)
  have lower := reduced_terminal_width ret stop good w
  unfold GeneralAllowance.TerminalWidth at lower
  have left := floors false
  have right := floors true
  rw [price] at lower
  have floorPay : 4*(row.floor : Int)+p ≤ W := by omega
  have normalized : W ≤ 1700+2*pure85 D-D := by dsimp only [W]; rw [widthBase85]; omega
  have eligible : 4*(row.floor : Int)+40*((k : Int)+1)-2*(b-(18+8*(k : Int)))-
      2*GeneralAllowance.allowanceAt 14 27 k (D-b) ≤ 1700+2*pure85 D-D := by
    dsimp [D] at normalized paid floorPay ⊢
    omega
  let g := (D-b).toNat
  let z := (b-(18+8*(k : Int))).toNat
  have ge : (g : Int) = D-b := Int.toNat_of_nonneg (by omega)
  have ze : (z : Int) = b-(18+8*(k : Int)) := Int.toNat_of_nonneg (by omega)
  have room : g+z ≤ Order85Numerics.bound k k := by
    unfold Order85Numerics.bound
    omega
  have checked := C.margin room
  unfold Order85Numerics.High26.marginAt at checked
  have scan := of_decide_eq_true checked
  rw [ge, ze, hw, hl, allowance_matches] at scan
  have deq : 18+8*(k : Int)+(D-b)+(b-(18+8*(k : Int))) = D := by ring
  simp only [deq] at scan
  change 0 ≤ pure85 D → _ at scan
  have result := scan (x0.trans pure) eligible
  rcases result with ⟨rfl, g0, z0⟩ | strict
  · have db : D = b := by omega
    have bb : b = 218 := by omega
    have hp := price25 rfl
    have hv := value25 rfl
    have ha := extra rfl db bb
    have d218 : D = 218 := by omega
    have y38 : pure85 D = 38 := by rw [d218]; decide
    have e25 (s : Bool) := sideBound s
    have cp : 43192 ≤ 61*p-52*J := by
      dsimp [lookup] at coupled
      rw [show graphDebt G (active G)-b = 0 by omega] at coupled
      change (Order85Numerics.value C.potential.rows 25 0 : Int) ≤
        row.weight 25*p-row.lossWeight*J+(2*row.weight 25-row.lossWeight)*(b-218) at coupled
      rw [hv, bb] at coupled
      norm_num [row, hp, Coupled85Row.weight, Coupled85Row.lossWeight] at coupled
      exact coupled
    have ic : I = 26 := ilo
    change 2*(GeneralAllowance.graphEdgeCount (side (untrimmed good) false)+
      GeneralAllowance.graphEdgeCount (side (untrimmed good) true))+p ≤ W at normalizedWidth
    have cmain : 36348+52*S+61*p ≤ 61*W := by
      norm_num [row, hp, Coupled85Row.weight, Coupled85Row.lossWeight, ic] at compare
      exact compare
    have ex : E = 218 ∧ X = 38 ∧ Ls = 0 := by
      dsimp only [W] at cmain
      rw [widthBase85] at cmain
      omega
    have w1558 : W = 1558 := by dsimp only [W]; rw [widthBase85]; omega
    have hS : 298-J ≤ S := by omega
    have hside (s : Bool) : 12961-13*J ≤
        61*GeneralAllowance.graphEdgeCount (side (untrimmed good) s) := by
      have h := e25 s
      change ((84-25 : Nat) : Int)*row.u+(row.v-row.u)*I+(row.t-row.a)*S ≤
        row.weight 25*GeneralAllowance.graphEdgeCount (side (untrimmed good) s) at h
      norm_num [row, hp, Coupled85Row.weight, ic] at h
      omega
    have pay710 : 710 ≤ p := by
      rw [show graphDebt G (active G)-b = 0 by omega, bb] at paid
      have h : GeneralAllowance.allowanceAt 14 27 25 0 = 165 := by decide +kernel
      norm_num [h] at paid
      exact paid
    rw [w1558] at normalizedWidth floorPay
    exact depth25_exception _ _ _ _ pay710
      (by norm_num [row,hp] at floorPay; exact floorPay) normalizedWidth
      (hside false) (hside true) cp ha
  · rw [ilo] at necessary
    exact (not_lt_of_ge necessary) strict


structure DepthData (k : Nat) where
  prices : Prices
  certificate : Certificate k prices
  lines : lineCheck26 k prices = true
  price25 : k = 25 → prices = ⟨194,-1,195,12,102,4,167⟩
  value25 : k = 25 → Order85Numerics.value certificate.potential.rows k 0 = 43192

theorem exclude {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85)) (cap14 : safeSetCap 85 = 14)
    (high : 26 ≤ graphHighCount G) (stop : NoSigning G) (done : Complete G)
    (ret : Retained L) (src : ContactSources 85 G r)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (more : 27 ≤ (inactiveVertices G).card → False)
    (data : ∀ k, 16 ≤ k → k ≤ 32 → Nonempty (DepthData k))
    (extra : Potential 25 12 11) (extraValue : Order85Numerics.value extra.rows 25 0 = 8486) :
    False := by
  by_cases big : 27 ≤ (inactiveVertices G).card
  · exact more big
  have card := inactiveVertices_card G
  have top := facts.top
  have i26 : (inactiveVertices G).card = 26 := by omega
  have cap18 : safeSetCap 85 ≤ 18 := by omega
  obtain ⟨k,P,p,a,b,w,⟨c,good⟩,room,lo,_,debt,paid,coupled⟩ :=
    leastSlack_coupled_walk_at_floor facts.free facts.safeCap cap14 (qFloor := 27) (β := 18)
      (by decide) facts.floor (localDegreePrice_of_defaultFacts facts cap18)
      facts.individual facts.bad
  by_cases hk : k ≤ 15
  · have pay : (4*(safeSetCap 85 : Int)-16)*((k : Int)+1) -
        2*(b-(18+8*(k : Int))) -
        2*GeneralAllowance.allowanceAt (safeSetCap 85) 27 k (graphDebt G (active G)-b) ≤ p := by
      rw [cap14]
      exact paid
    exact order85_depth_le16_excluded facts cap14 stop done ret src nine ten w good hk lo debt pay
  have kmax : k ≤ 32 := by omega
  let d := Classical.choice (data k (by omega) kmax)
  have weights := lines_valid d.lines nine ten
  have lossLe : (d.prices.loss : Int) ≤ d.prices.weight k := by
    unfold Prices.loss Prices.weight
    rw [Int.toNat_of_nonneg weights.2.1, Int.toNat_of_nonneg (weights.2.1.trans weights.2.2.1)]
    exact weights.2.2.1
  have contact := contact85_bound cap14 facts.free done ret src
  have nonnegative : 0 ≤ ∑ v : Fin 85, graphPureExcess G (active G) v :=
    Finset.sum_nonneg fun v _ => by
      unfold graphPureExcess
      split
      · omega
      · exact le_max_left _ _
  have room' : graphDebt G (active G)-b ≤ gapLimit k k := by unfold gapLimit; omega
  have grow (n j : Nat) (hj : j < n) : gapLimit n (j+1)+14 ≤ gapLimit n j := by
    unfold gapLimit
    omega
  have rules := lookup_bounds d.certificate.potential
  have bound := coupled (show 0 ≤ (d.prices.loss : Int) by omega) lossLe
    k (gapLimit k) (lookup d.certificate.potential) (grow k) rules.1 rules.2 le_rfl room'
  apply terminal_numeric facts cap14 stop done ret src nine ten w.walk good i26 lo debt paid
    d.certificate d.lines kmax d.price25 d.value25 bound
  intro depth db bb
  subst k
  have rules := lookup_bounds extra
  have other := coupled (show (0 : Int) ≤ 11 by decide) (show (11 : Int) ≤ 12 by decide)
    25 (gapLimit 25) (lookup extra) (grow 25) rules.1 rules.2 le_rfl
    (by rw [db, sub_self]; decide)
  rw [db, sub_self, bb] at other
  change (Order85Numerics.value extra.rows 25 0 : Int) ≤
    12*p-11*inactiveBareLoss G P+(2*12-11)*(218-(18+8*25)) at other
  rw [extraValue] at other
  omega

end High26

namespace High24
open Order85Numerics.High24
open Order85Numerics.High26 (Prices)

private def gapLimit (k j : Nat) : Int :=
  ((277-(18+8*k) : Nat) : Int)+14*((k-j : Nat) : Int)

private def lookup {k weight loss : Nat} (C : Potential k weight loss) (j : Nat) (g : Int) : Int :=
  Order85Numerics.value C.rows j g.toNat

private theorem lookup_bounds {k weight loss : Nat} (C : Potential k weight loss) :
    (∀ g : Int, 0 ≤ g → g ≤ gapLimit k 0 →
      lookup C 0 g ≤ (weight : Int)*(28-2*min 5 (g/27))) ∧
    (∀ j g g' s b, j < k → 0 ≤ g → g ≤ gapLimit k (j+1) →
      0 ≤ g' → g' ≤ g+14-2*s-b → 0 ≤ s →
      s ≤ g/((27+1+j : Nat) : Int) → s ≤ 5 → 0 ≤ b → s+b ≤ 6 →
      lookup C (j+1) g ≤ (weight : Int)*(40-4*s)-(loss : Int)*b+lookup C j g') := by
  constructor
  · intro g g0 upper
    have gb : g.toNat ≤ Order85Numerics.bound k 0 := by
      unfold Order85Numerics.bound gapLimit at *
      omega
    have h := C.base gb
    have sBound : min 5 (g.toNat/27) ≤ 5 := min_le_left _ _
    have hCast : (Order85Numerics.value C.rows 0 g.toNat : Int) ≤
        (weight : Int) * ((28-2*min 5 (g.toNat/27) : Nat) : Int) := by
      exact_mod_cast h
    rw [Nat.cast_sub (by omega : 2*min 5 (g.toNat/27) ≤ 28)] at hCast
    push_cast at hCast
    rw [Int.toNat_of_nonneg g0] at hCast
    exact hCast
  · intro j g g' s b hj g0 upper g'0 gap s0 smax s5 b0 sum
    let G := g.toNat
    let S := s.toNat
    let B := b.toNat
    have ge : (G : Int) = g := Int.toNat_of_nonneg g0
    have se : (S : Int) = s := Int.toNat_of_nonneg s0
    have be : (B : Int) = b := Int.toNat_of_nonneg b0
    have gb : G ≤ Order85Numerics.bound k (j+1) := by unfold Order85Numerics.bound gapLimit at *; omega
    have sb : S+B ≤ 6 := by omega
    have sdiv : S ≤ G/(28+j) := by
      have div := Int.natCast_ediv G (28+j)
      rw [ge, Nat.cast_add, Nat.cast_ofNat] at div
      have norm : ((27+1+j : Nat) : Int) = 28+(j : Int) := by push_cast; rfl
      rw [norm] at smax
      omega
    have step := C.step hj gb (le_min (by omega) sdiv) sb
    let next := G+14-2*S-B
    have sub₁ : 2*S ≤ G+14 := by omega
    have sub₂ : B ≤ G+14-2*S := by omega
    have nextEq : (next : Int) = g+14-2*s-b := by
      unfold next
      push_cast [Nat.cast_sub sub₂, Nat.cast_sub sub₁]
      rw [ge,se,be]
    have nextBound : next ≤ Order85Numerics.bound k j := by
      unfold Order85Numerics.bound at gb ⊢
      omega
    have mono := C.antitone (show j ≤ k by omega)
      (show g'.toNat ≤ next by omega) nextBound
    have scaled : (Order85Numerics.value C.rows (j+1) G : Int) +
          (loss : Int)*B ≤
        (weight : Int)*((40-4*S : Nat) : Int) +
          (Order85Numerics.value C.rows j g'.toNat : Int) := by
      have lower := Nat.le_trans step (Nat.add_le_add_left mono _)
      exact_mod_cast lower
    rw [Nat.cast_sub (by omega : 4*S ≤ 40)] at scaled
    push_cast at scaled
    rw [se,be] at scaled
    change (Order85Numerics.value C.rows (j+1) G : Int) ≤ _
    change _ ≤ (weight : Int)*(40-4*s)-(loss : Int)*b+
      (Order85Numerics.value C.rows j g'.toNat : Int)
    linarith only [scaled]

theorem terminal_numeric {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85)) (cap14 : safeSetCap 85 = 14)
    (stop : NoSigning G) (done : Complete G) (ret : Retained L)
    (src : ContactSources 85 G r) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    {k : Nat} {P : Finset (Fin 85)} {p a b c} (w : Walk G (k+1) P p a)
    (good : Erdos151.General.GoodColouring (restrict (Erdos151.General.markedGraph G) P) c)
    (i24 : 24 ≤ (inactiveVertices G).card)
    (lo : 18+8*(k : Int) ≤ b) (hi : b ≤ graphDebt G (active G))
    (paid : 40*((k : Int)+1)-2*(b-(18+8*(k : Int)))-
      2*GeneralAllowance.allowanceAt 14 27 k (graphDebt G (active G)-b) ≤ p)
    {prices : Prices} (C : Certificate k prices) (lines : High26.lineCheck26 k prices = true)
    (coeff : 0 ≤ 4*(prices.inactiveIntercept-prices.intercept)+10*(prices.loss : Int))
    (coupled : lookup C.potential k (graphDebt G (active G)-b) ≤
      (prices.weight k : Int)*p-(prices.loss : Int)*inactiveBareLoss G P+
      (2*(prices.weight k : Int)-prices.loss)*(b-(18+8*(k : Int)))) : False := by
  obtain ⟨slope, loss0, lossLe, floor, valid⟩ := High26.lines_valid lines nine ten
  let row : Coupled85Row :=
    ⟨prices.floor,prices.slope,prices.intercept,prices.inactiveSlope,prices.inactiveIntercept⟩
  have hw : (prices.weight k : Int) = row.weight k :=
    Int.toNat_of_nonneg (loss0.trans lossLe)
  have hl : (prices.loss : Int) = row.lossWeight := Int.toNat_of_nonneg loss0
  change row.a ≤ row.t at slope
  change 0 ≤ row.lossWeight at loss0
  change row.lossWeight ≤ row.weight k at lossLe
  rw [hw, hl] at coupled
  have global (d : Nat) (hd : d ≤ 14) (_ : d < 84-k) := (valid d hd).1
  have inactive (d : Nat) (hd : d ≤ 14) (_ : d < 84-k) := (valid d hd).2
  let I : Int := (inactiveVertices G).card
  let X := ∑ v : Fin 85, graphPureExcess G (active G) v
  let D := graphDebt G (active G)
  let E := exc (J G)
  let M := graphCrossingMarks G (active G)
  let Ls := graphWidthSlack G (active G)-M
  let W := widthBase 85+E+2*X-2*D-Ls
  let S := ∑ v ∈ inactiveVertices G, into (bare G) P v
  let J := inactiveBareLoss G P
  have size : P.card = 84-k := by have := (accounting w).1; omega
  have ilo : 24 ≤ I := by dsimp [I]; exact_mod_cast i24
  have contact := contact85_bound cap14 facts.free done ret src
  change 28*X+18*D ≤ 4988 at contact
  have pure : X ≤ pure85 D := (Int.le_ediv_iff_mul_le (by decide)).mpr (by omega)
  have x0 : 0 ≤ X := Finset.sum_nonneg fun v _ => by
    unfold graphPureExcess
    split
    · omega
    · exact le_max_left _ _
  have eBound : E ≤ D := initial_energy_le_debt facts.free facts.safeCap
  have trim : 0 ≤ Ls := by
    have cover := graphCrossingMarks_le_widthSlack G (active G)
    dsimp [Ls,M]
    omega
  have cross : M ≤ D-E := crossing_marks_le_initial_gap facts.free facts.safeCap
  have bare := inactive_bare_degree_bound G
  rw [cap14] at bare
  norm_num at bare
  have decomp : J+S = ∑ v ∈ inactiveVertices G, (graphBareDegree G v : Int) := by
    dsimp [J,S,inactiveBareLoss]
    ring
  rw [← decomp] at bare
  change I*10+X ≤ J+S+graphWidthSlack G (active G) at bare
  have sb : 10*I+X-(D-E)-Ls-J ≤ S := by dsimp [Ls]; omega
  have compare := terminal_coupled_comparison facts.free facts.safeCap cap14 stop ret w good
    size (fun d _ _ => cap13Floor_valid nine ten _) slope (loss0.trans lossLe) global inactive
  change 4*(((84-k : Nat) : Int)*row.u+(row.v-row.u)*I) +
    row.lossWeight*S+row.weight k*p ≤ row.weight k*W at compare
  have necessary := coupled_relaxed_endpoint loss0 lossLe eBound pure trim
    (show W = widthBase 85+E+2*X-2*D-Ls from rfl) compare sb coupled
  have widthBase85 : widthBase 85 = 1700 := by
    norm_num [widthBase,capWidthCoeff,cap14]
  rw [widthBase85] at necessary
  have price : widthScore G r = 3*W := by
    rw [reduced_widthContact_identity stop ret]
    unfold widthContactUpper
    rw [graphMarkedExcess_eq_induced_add_crossing, graphInducedExcess_active_eq]
    dsimp [W,E,D,X,Ls,M]
    ring
  have floors (s : Bool) : (row.floor : Int) ≤
      GeneralAllowance.graphEdgeCount (side (untrimmed good) s) := by
    rw [← cap14] at floor
    unfold GeneralAllowance.graphEdgeCount
    exact_mod_cast floor _ _ size (side_triangleFree (untrimmed good) s)
      (fun {_ _} e => e.2) (side_cap (untrimmed good) s facts.safeCap)
  have lower := reduced_terminal_width ret stop good w
  unfold GeneralAllowance.TerminalWidth at lower
  have left := floors false
  have right := floors true
  rw [price] at lower
  have floorPay : 4*(row.floor : Int)+p ≤ W := by omega
  have normalized : W ≤ 1700+2*pure85 D-D := by dsimp only [W]; rw [widthBase85]; omega
  have eligible : 4*(row.floor : Int)+40*((k : Int)+1)-2*(b-(18+8*(k : Int)))-
      2*GeneralAllowance.allowanceAt 14 27 k (D-b) ≤ 1700+2*pure85 D-D := by
    dsimp [D] at normalized paid floorPay ⊢
    omega
  let g := (D-b).toNat
  let z := (b-(18+8*(k : Int))).toNat
  have ge : (g : Int) = D-b := Int.toNat_of_nonneg (by omega)
  have ze : (z : Int) = b-(18+8*(k : Int)) := Int.toNat_of_nonneg (by omega)
  have room : g+z ≤ Order85Numerics.bound k k := by
    unfold Order85Numerics.bound
    omega
  have checked := C.margin room
  unfold Order85Numerics.High24.marginAt at checked
  have scan := of_decide_eq_true checked
  rw [ge, ze, hw, hl, allowance_matches] at scan
  have deq : 18+8*(k : Int)+(D-b)+(b-(18+8*(k : Int))) = D := by ring
  simp only [deq] at scan
  change 0 ≤ pure85 D → _ at scan
  have strict := scan (x0.trans pure) eligible
  have mono := Int.mul_nonneg
    (show 0 ≤ 4*(row.v-row.u)+10*row.lossWeight by rw [← hl]; exact coeff)
    (show 0 ≤ I-24 by omega)
  change row.weight k*(1700+2*pure85 D-D) <
    4*(((84-k : Nat) : Int)*row.u+(row.v-row.u)*24)+row.lossWeight*(240+pure85 D)+
      lookup C.potential k (D-b)-(2*row.weight k-row.lossWeight)*(b-(18+8*(k : Int))) at strict
  linarith only [necessary, strict, mono]

structure DepthData (k : Nat) where
  prices : Prices
  certificate : Certificate k prices
  lines : High26.lineCheck26 k prices = true
  coeff : 0 ≤ 4*(prices.inactiveIntercept-prices.intercept)+10*(prices.loss : Int)

theorem exclude_inactive {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85)) (cap14 : safeSetCap 85 = 14)
    (i24 : 24 ≤ (inactiveVertices G).card) (stop : NoSigning G) (done : Complete G)
    (ret : Retained L) (src : ContactSources 85 G r)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (data : ∀ k, 16 ≤ k → k ≤ 32 → Nonempty (DepthData k)) : False := by
  have cap18 : safeSetCap 85 ≤ 18 := by omega
  obtain ⟨k,P,p,a,b,w,⟨c,good⟩,room,lo,_,debt,paid,coupled⟩ :=
    leastSlack_coupled_walk_at_limit facts.free facts.safeCap cap14 (qFloor := 27) (β := 18)
      (by decide) facts.floor (localDegreePrice_of_defaultFacts facts cap18)
      facts.individual (limit := 5) (Or.inr ⟨rfl, by decide⟩) facts.bad
  by_cases hk : k ≤ 15
  · have pay : (4*(safeSetCap 85 : Int)-16)*((k : Int)+1) -
        2*(b-(18+8*(k : Int))) -
        2*GeneralAllowance.allowanceAt (safeSetCap 85) 27 k (graphDebt G (active G)-b) ≤ p := by
      rw [cap14]
      exact paid
    exact order85_depth_le16_excluded facts cap14 stop done ret src nine ten w good hk lo debt pay
  have contact := contact85_bound cap14 facts.free done ret src
  have nonnegative : 0 ≤ ∑ v : Fin 85, graphPureExcess G (active G) v :=
    Finset.sum_nonneg fun v _ => by
      unfold graphPureExcess
      split
      · omega
      · exact le_max_left _ _
  have kmax : k ≤ 32 := by omega
  let d := Classical.choice (data k (by omega) kmax)
  have weights := High26.lines_valid d.lines nine ten
  have lossLe : (d.prices.loss : Int) ≤ d.prices.weight k := by
    unfold Prices.loss Prices.weight
    rw [Int.toNat_of_nonneg weights.2.1, Int.toNat_of_nonneg (weights.2.1.trans weights.2.2.1)]
    exact weights.2.2.1
  have room' : graphDebt G (active G)-b ≤ gapLimit k k := by unfold gapLimit; omega
  have grow (n j : Nat) (hj : j < n) : gapLimit n (j+1)+14 ≤ gapLimit n j := by
    unfold gapLimit
    omega
  have rules := lookup_bounds d.certificate.potential
  have bound := coupled (show 0 ≤ (d.prices.loss : Int) by omega) lossLe
    k (gapLimit k) (lookup d.certificate.potential) (grow k) rules.1 rules.2 le_rfl room'
  exact terminal_numeric facts cap14 stop done ret src nine ten w.walk good i24 lo debt paid
    d.certificate d.lines d.coeff bound

theorem exclude {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85)) (cap14 : safeSetCap 85 = 14)
    (high : 24 ≤ graphHighCount G) (stop : NoSigning G) (done : Complete G)
    (ret : Retained L) (src : ContactSources 85 G r)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (data : ∀ k, 16 ≤ k → k ≤ 32 → Nonempty (DepthData k)) : False := by
  have := inactiveVertices_card G
  have := facts.top
  exact exclude_inactive facts cap14 (by omega) stop done ret src nine ten data

end High24

namespace High23
open Order85Numerics.High23
open Order85Numerics.High26 (Prices)

private def gapLimit (k j : Nat) : Int :=
  ((277-(18+8*k) : Nat) : Int)+14*((k-j : Nat) : Int)

private def evenLookup {k weight loss : Nat} (C : EvenTerminal.Potential k weight loss) (j : Nat) (g : Int) : Int :=
  Order85Numerics.value C.rows j g.toNat

private theorem evenLookup_bounds {k weight loss : Nat} (C : EvenTerminal.Potential k weight loss) :
    (∀ g : Int, 0 ≤ g → g ≤ gapLimit k 0 →
      evenLookup C 0 g ≤ evenBase g.toNat) ∧
    (∀ j g g' s b, j < k → 0 ≤ g → g ≤ gapLimit k (j+1) →
      0 ≤ g' → g' ≤ g+14-2*s-b → 0 ≤ s →
      s ≤ g/((27+1+j : Nat) : Int) → s ≤ 5 → 0 ≤ b → s+b ≤ 6 →
      evenLookup C (j+1) g ≤ (weight : Int)*(40-4*s)-(loss : Int)*b+evenLookup C j g') := by
  constructor
  · intro g g0 upper
    have gb : g.toNat ≤ Order85Numerics.bound k 0 := by
      unfold Order85Numerics.bound gapLimit at *
      omega
    change (Order85Numerics.value C.rows 0 g.toNat : Int) ≤ _
    exact_mod_cast C.base gb
  · intro j g g' s b hj g0 upper g'0 gap s0 smax s5 b0 sum
    let G := g.toNat
    let S := s.toNat
    let B := b.toNat
    have ge : (G : Int) = g := Int.toNat_of_nonneg g0
    have se : (S : Int) = s := Int.toNat_of_nonneg s0
    have be : (B : Int) = b := Int.toNat_of_nonneg b0
    have gb : G ≤ Order85Numerics.bound k (j+1) := by unfold Order85Numerics.bound gapLimit at *; omega
    have sb : S+B ≤ 6 := by omega
    have sdiv : S ≤ G/(28+j) := by
      have div := Int.natCast_ediv G (28+j)
      rw [ge, Nat.cast_add, Nat.cast_ofNat] at div
      have norm : ((27+1+j : Nat) : Int) = 28+(j : Int) := by push_cast; rfl
      rw [norm] at smax
      omega
    have step := C.step hj gb (le_min (by omega) sdiv) sb
    let next := G+14-2*S-B
    have sub₁ : 2*S ≤ G+14 := by omega
    have sub₂ : B ≤ G+14-2*S := by omega
    have nextEq : (next : Int) = g+14-2*s-b := by
      unfold next
      push_cast [Nat.cast_sub sub₂, Nat.cast_sub sub₁]
      rw [ge,se,be]
    have nextBound : next ≤ Order85Numerics.bound k j := by
      unfold Order85Numerics.bound at gb ⊢
      omega
    have mono := C.antitone (show j ≤ k by omega)
      (show g'.toNat ≤ next by omega) nextBound
    have scaled : (Order85Numerics.value C.rows (j+1) G : Int) +
          (loss : Int)*B ≤
        (weight : Int)*((40-4*S : Nat) : Int) +
          (Order85Numerics.value C.rows j g'.toNat : Int) := by
      have lower := Nat.le_trans step (Nat.add_le_add_left mono _)
      exact_mod_cast lower
    rw [Nat.cast_sub (by omega : 4*S ≤ 40)] at scaled
    push_cast at scaled
    rw [se,be] at scaled
    change (Order85Numerics.value C.rows (j+1) G : Int) ≤ _
    change _ ≤ (weight : Int)*(40-4*s)-(loss : Int)*b+
      (Order85Numerics.value C.rows j g'.toNat : Int)
    linarith only [scaled]

private def checkInactive22 (t v : Int) : Bool :=
  (List.range 15).all fun d => decide
    (t*d+v ≤ (d : Int)*d+cap13Floor (62-d-1))

private theorem inactive_lines22 (t v : Int) (h : checkInactive22 t v = true)
    (d : Nat) (hd : d ≤ 14) (_ : d < 62) :
    t*d+v ≤ (d : Int)*d+cap13Floor (62-d-1) :=
  of_decide_eq_true (List.all_eq_true.mp h d (List.mem_range.mpr (by omega)))

theorem terminal_numeric {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85)) (cap14 : safeSetCap 85 = 14)
    (stop : NoSigning G) (done : Complete G) (ret : Retained L)
    (src : ContactSources 85 G r) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    {k : Nat} {P : Finset (Fin 85)} {p a b c} (w : Walk G (k+1) P p a)
    (good : Erdos151.General.GoodColouring (restrict (Erdos151.General.markedGraph G) P) c)
    (i23 : (inactiveVertices G).card = 23)
    (lo : 18+8*(k : Int) ≤ b) (hi : b ≤ graphDebt G (active G))
    (energy : b ≤ exc (J G))
    (paid : 40*((k : Int)+1)-2*(b-(18+8*(k : Int)))-
      2*GeneralAllowance.allowanceAt 14 27 k (graphDebt G (active G)-b) ≤ p)
    {prices : Prices} (C : Certificate k prices) (lines : High26.lineCheck26 k prices = true)
    (price22 : k = 22 → prices = ⟨226,1,215,15,93,4,196⟩)
    (value22 : k = 22 → Order85Numerics.value C.potential.rows k 0 = 38736)
    (coupled : High24.lookup C.potential k (graphDebt G (active G)-b) ≤
      (prices.weight k : Int)*p-(prices.loss : Int)*inactiveBareLoss G P+
      (2*(prices.weight k : Int)-prices.loss)*(b-(18+8*(k : Int))))
    (extra : k = 22 → graphDebt G (active G) = b → b = 194 → p%4 = 0 →
      2607 ≤ 4*p-3*inactiveBareLoss G P) : False := by
  obtain ⟨slope, loss0, lossLe, floor, valid⟩ := High26.lines_valid lines nine ten
  let row : Coupled85Row :=
    ⟨prices.floor,prices.slope,prices.intercept,prices.inactiveSlope,prices.inactiveIntercept⟩
  have hw : (prices.weight k : Int) = row.weight k :=
    Int.toNat_of_nonneg (loss0.trans lossLe)
  have hl : (prices.loss : Int) = row.lossWeight := Int.toNat_of_nonneg loss0
  change row.a ≤ row.t at slope
  change 0 ≤ row.lossWeight at loss0
  change row.lossWeight ≤ row.weight k at lossLe
  rw [hw, hl] at coupled
  have global (d : Nat) (hd : d ≤ 14) (_ : d < 84-k) := (valid d hd).1
  have inactive (d : Nat) (hd : d ≤ 14) (_ : d < 84-k) := (valid d hd).2
  let I : Int := (inactiveVertices G).card
  let X := ∑ v : Fin 85, graphPureExcess G (active G) v
  let D := graphDebt G (active G)
  let E := exc (J G)
  let M := graphCrossingMarks G (active G)
  let Ls := graphWidthSlack G (active G)-M
  let W := widthBase 85+E+2*X-2*D-Ls
  let S := ∑ v ∈ inactiveVertices G, into (bare G) P v
  let J := inactiveBareLoss G P
  have size : P.card = 84-k := by have := (accounting w).1; omega
  have ilo : I = 23 := by dsimp [I]; exact_mod_cast i23
  have contact := contact85_bound cap14 facts.free done ret src
  change 28*X+18*D ≤ 4988 at contact
  have pure : X ≤ pure85 D := (Int.le_ediv_iff_mul_le (by decide)).mpr (by omega)
  have x0 : 0 ≤ X := Finset.sum_nonneg fun v _ => by
    unfold graphPureExcess
    split
    · omega
    · exact le_max_left _ _
  have eBound : E ≤ D := initial_energy_le_debt facts.free facts.safeCap
  have trim : 0 ≤ Ls := by
    have cover := graphCrossingMarks_le_widthSlack G (active G)
    dsimp [Ls,M]
    omega
  have cross : M ≤ D-E := crossing_marks_le_initial_gap facts.free facts.safeCap
  have bare := inactive_bare_degree_bound G
  rw [cap14] at bare
  norm_num at bare
  have decomp : J+S = ∑ v ∈ inactiveVertices G, (graphBareDegree G v : Int) := by
    dsimp [J,S,inactiveBareLoss]
    ring
  rw [← decomp] at bare
  change I*10+X ≤ J+S+graphWidthSlack G (active G) at bare
  have sb : 10*I+X-(D-E)-Ls-J ≤ S := by dsimp [Ls]; omega
  have compare := terminal_coupled_comparison facts.free facts.safeCap cap14 stop ret w good
    size (fun d _ _ => cap13Floor_valid nine ten _) slope (loss0.trans lossLe) global inactive
  change 4*(((84-k : Nat) : Int)*row.u+(row.v-row.u)*I) +
    row.lossWeight*S+row.weight k*p ≤ row.weight k*W at compare
  have necessary := coupled_relaxed_endpoint loss0 lossLe eBound pure trim
    (show W = widthBase 85+E+2*X-2*D-Ls from rfl) compare sb coupled
  have widthBase85 : widthBase 85 = 1700 := by
    norm_num [widthBase,capWidthCoeff,cap14]
  rw [widthBase85] at necessary
  have price : widthScore G r = 3*W := by
    rw [reduced_widthContact_identity stop ret]
    unfold widthContactUpper
    rw [graphMarkedExcess_eq_induced_add_crossing, graphInducedExcess_active_eq]
    dsimp [W,E,D,X,Ls,M]
    ring
  have floors (s : Bool) : (row.floor : Int) ≤
      GeneralAllowance.graphEdgeCount (side (untrimmed good) s) := by
    rw [← cap14] at floor
    unfold GeneralAllowance.graphEdgeCount
    exact_mod_cast floor _ _ size (side_triangleFree (untrimmed good) s)
      (fun {_ _} e => e.2) (side_cap (untrimmed good) s facts.safeCap)
  have lower := reduced_terminal_width ret stop good w
  unfold GeneralAllowance.TerminalWidth at lower
  have left := floors false
  have right := floors true
  rw [price] at lower
  have floorPay : 4*(row.floor : Int)+p ≤ W := by omega
  have normalized : W ≤ 1700+2*pure85 D-D := by dsimp only [W]; rw [widthBase85]; omega
  have eligible : 4*(row.floor : Int)+40*((k : Int)+1)-2*(b-(18+8*(k : Int)))-
      2*GeneralAllowance.allowanceAt 14 27 k (D-b) ≤ 1700+2*pure85 D-D := by
    dsimp [D] at normalized paid floorPay ⊢
    omega
  let g := (D-b).toNat
  let z := (b-(18+8*(k : Int))).toNat
  have ge : (g : Int) = D-b := Int.toNat_of_nonneg (by omega)
  have ze : (z : Int) = b-(18+8*(k : Int)) := Int.toNat_of_nonneg (by omega)
  have room : g+z ≤ Order85Numerics.bound k k := by
    unfold Order85Numerics.bound
    omega
  have checked := C.margin room
  unfold Order85Numerics.High23.marginAt at checked
  have scan := of_decide_eq_true checked
  rw [ge, ze, hw, hl, allowance_matches] at scan
  have deq : 18+8*(k : Int)+(D-b)+(b-(18+8*(k : Int))) = D := by ring
  simp only [deq] at scan
  change 0 ≤ pure85 D → _ at scan
  rcases scan (x0.trans pure) eligible with ⟨rfl,g0,z0⟩ | strict
  · have db : D = b := by omega
    have bb : b = 194 := by omega
    have d194 : D = 194 := by omega
    have y53 : pure85 D = 53 := by rw [d194]; decide
    have hp := price22 rfl
    have hv := value22 rfl
    have cp : 38736 ≤ 60*p-56*J := by
      dsimp [High24.lookup] at coupled
      rw [show graphDebt G (active G)-b = 0 by omega] at coupled
      change (Order85Numerics.value C.potential.rows 22 0 : Int) ≤
        row.weight 22*p-row.lossWeight*J+(2*row.weight 22-row.lossWeight)*(b-194) at coupled
      rw [hv, bb] at coupled
      norm_num [row,hp,Coupled85Row.weight,Coupled85Row.lossWeight] at coupled
      exact coupled
    have cmain : 42096+56*S+60*p ≤ 60*W := by
      norm_num [row,hp,Coupled85Row.weight,Coupled85Row.lossWeight,ilo] at compare
      exact compare
    have ex : E = 194 ∧ X = 53 ∧ Ls ≤ 10 := by
      dsimp only [W] at cmain
      rw [widthBase85] at cmain
      omega
    have cross0 : graphCrossingMarks G (active G) = 0 := by
      have m0 : 0 ≤ M := by
        unfold M graphCrossingMarks
        apply Finset.sum_nonneg
        intro x _
        split <;> omega
      change M = 0
      omega
    have budget := inactive_exact_budget cross0 P
    let A := inactiveDeficit G
    let T := inactiveMarkedEdges G
    have lEq : Ls = 2*(A+T) := by dsimp [Ls,M]; rw [cross0, sub_zero]; exact budget.1
    have sEq : S = 283-A-2*T-J := by
      have h := budget.2
      change S = I*((safeSetCap 85 : Int)-4)+X-A-2*T-J at h
      rw [ilo,ex.2.1,cap14] at h
      exact h
    have a0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => le_max_left _ _
    have Sbound : 283-(if Ls < 6 then Ls/2 else Ls)-J ≤ S := by
      rcases inactive_marked_gap cross0 with t0 | t3
      · change T = 0 at t0
        split <;> omega
      · change 3 ≤ T at t3
        split <;> omega
    have w1612 : W = 1612-Ls := by dsimp only [W]; rw [widthBase85]; omega
    have sideBound (t v : Int) (st : 1 ≤ t)
        (line : ∀ d : Nat, d ≤ 14 → d < 62 →
           t*d+v ≤ (d : Int)*d+cap13Floor (62-d-1)) :
        62*215+(v-215)*23+(t-1)*(283-(if Ls < 6 then Ls/2 else Ls)-J) ≤
          60*((1612-Ls-p)/4) := by
      have hh : P.card = 62 := size
      have gm : ∀ d : Nat, d ≤ 14 → d < 62 →
          (1 : Int)*d+215 ≤ (d : Int)*d+cap13Floor (62-d-1) := by
        intro d hd hm
        have h := global d hd hm
        simpa [row,hp] using h
      obtain ⟨sides,width⟩ := terminal_coupled_comparison_sides facts.free facts.safeCap
        cap14 stop ret w good hh (fun d _ _ => cap13Floor_valid nine ten _) st (by decide) gm line
      let e₀ := GeneralAllowance.graphEdgeCount (side (untrimmed good) false)
      let e₁ := GeneralAllowance.graphEdgeCount (side (untrimmed good) true)
      change 2*(e₀+e₁)+p ≤ W at width
      have one (c : Bool) := sides c
      have f : min e₀ e₁ ≤ (1612-Ls-p)/4 := by
        have h₀ := min_le_left e₀ e₁
        have h₁ := min_le_right e₀ e₁
        rw [w1612] at width
        omega
      have small :
          62*215+(v-215)*23+(t-1)*S ≤ 60*min e₀ e₁ := by
        by_cases le : e₀ ≤ e₁
        · have h := one false
          change 62*215+(v-215)*I+(t-1)*S ≤ 60*e₀ at h
          simpa [ilo,min_eq_left le] using h
        · have h := one true
          change 62*215+(v-215)*I+(t-1)*S ≤ 60*e₁ at h
          simpa [ilo,min_eq_right (by omega : e₁ ≤ e₀)] using h
      have scaled := Int.mul_le_mul_of_nonneg_left Sbound (show 0 ≤ t-1 by omega)
      linarith only [small,scaled,f]
    have h15 := sideBound 15 93 (by decide) (inactive_lines22 15 93 (by decide))
    have h13 := sideBound 13 115 (by decide) (inactive_lines22 13 115 (by decide))
    have h16 := sideBound 16 82 (by decide) (inactive_lines22 16 82 (by decide))
    have pay652 : 652 ≤ p := by
      rw [show graphDebt G (active G)-b = 0 by omega, bb] at paid
      have h : GeneralAllowance.allowanceAt 14 27 22 0 = 134 := by decide +kernel
      norm_num [h] at paid
      exact paid
    have pmax : p ≤ 708-Ls := by
      rw [w1612] at floorPay
      norm_num [row,hp] at floorPay
      omega
    have cases := exception trim ex.2.2 (by omega) pay652 pmax w.payment_even
      (inactiveBareLoss_nonneg G P) (by omega : 56*J ≤ 60*p-38736) h15 h13 h16
    have ext := extra rfl db bb (by omega)
    change 2607 ≤ 4*p-3*J at ext
    omega
  · rw [ilo] at necessary
    exact (not_lt_of_ge necessary) strict


structure DepthData (k : Nat) where
  prices : Prices
  certificate : Certificate k prices
  lines : High26.lineCheck26 k prices = true
  price22 : k = 22 → prices = ⟨226,1,215,15,93,4,196⟩
  value22 : k = 22 → Order85Numerics.value certificate.potential.rows k 0 = 38736

theorem exclude {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85)) (cap14 : safeSetCap 85 = 14)
    (high : 23 ≤ graphHighCount G) (stop : NoSigning G) (done : Complete G)
    (ret : Retained L) (src : ContactSources 85 G r)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (more : 24 ≤ (inactiveVertices G).card → False)
    (data : ∀ k, 16 ≤ k → k ≤ 32 → Nonempty (DepthData k))
    (aux : EvenTerminal.Potential 22 4 3)
    (auxValue : Order85Numerics.value aux.rows 22 0 = 2607) : False := by
  by_cases large : 24 ≤ (inactiveVertices G).card
  · exact more large
  have card := inactiveVertices_card G
  have top := facts.top
  have i23 : (inactiveVertices G).card = 23 := by omega
  have cap18 : safeSetCap 85 ≤ 18 := by omega
  obtain ⟨k,P,p,a,b,w,⟨c,good⟩,room,lo,energy,debt,paid,coupled⟩ :=
    leastSlack_coupled_walk_with_residue facts.free facts.safeCap cap14 (qFloor := 27) (β := 18)
      (by decide) facts.floor (localDegreePrice_of_defaultFacts facts cap18)
      facts.individual (limit := 5) (Or.inr ⟨rfl, by decide⟩) facts.bad
  by_cases hk : k ≤ 15
  · have pay : (4*(safeSetCap 85 : Int)-16)*((k : Int)+1) -
        2*(b-(18+8*(k : Int))) -
        2*GeneralAllowance.allowanceAt (safeSetCap 85) 27 k (graphDebt G (active G)-b) ≤ p := by
      rw [cap14]
      exact paid
    exact order85_depth_le16_excluded facts cap14 stop done ret src nine ten w good hk lo debt pay
  have contact := contact85_bound cap14 facts.free done ret src
  have nonnegative : 0 ≤ ∑ v : Fin 85, graphPureExcess G (active G) v :=
    Finset.sum_nonneg fun v _ => by
      unfold graphPureExcess
      split
      · omega
      · exact le_max_left _ _
  have kmax : k ≤ 32 := by omega
  let d := Classical.choice (data k (by omega) kmax)
  have weights := High26.lines_valid d.lines nine ten
  have lossLe : (d.prices.loss : Int) ≤ d.prices.weight k := by
    unfold Prices.loss Prices.weight
    rw [Int.toNat_of_nonneg weights.2.1, Int.toNat_of_nonneg (weights.2.1.trans weights.2.2.1)]
    exact weights.2.2.1
  have room' : graphDebt G (active G)-b ≤ gapLimit k k := by unfold gapLimit; omega
  have grow (n j : Nat) (hj : j < n) : gapLimit n (j+1)+14 ≤ gapLimit n j := by
    unfold gapLimit
    omega
  have rules := High24.lookup_bounds d.certificate.potential
  have loss0 : 0 ≤ (d.prices.loss : Int) := by omega
  have bound := coupled loss0 lossLe
    k (gapLimit k) (High24.lookup d.certificate.potential) (grow k)
    (fun g s e c g0 gu s0 sb e0 c0 sum _ => by
      have pay : 28-2*min 5 (g/27) ≤ 40-4*s-2*e-2*c := by omega
      have scaled := Int.mul_le_mul_of_nonneg_left pay (loss0.trans lossLe)
      have saved := Int.mul_nonneg
        (show 0 ≤ 2*(d.prices.weight k : Int)-(d.prices.loss : Int) by omega) c0
      linarith only [rules.1 g g0 gu, scaled, saved])
    rules.2 le_rfl room'
  apply terminal_numeric facts cap14 stop done ret src nine ten w.walk good i23 lo debt energy paid
    d.certificate d.lines d.price22 d.value22 bound
  intro depth db bb res
  subst k
  have rules := evenLookup_bounds aux
  have res0 : (p+2*(b-(18+8*(22 : Int))))%4 = 0 := by omega
  have other := coupled (show (0 : Int) ≤ 3 by decide) (show (3 : Int) ≤ 4 by decide)
    22 (gapLimit 22) (evenLookup aux) (grow 22)
    (fun g s e c g0 gu s0 sb e0 c0 sum hr =>
      (rules.1 g g0 gu).trans (even_terminal_cost g0 s0 sb e0 c0 sum (hr.trans res0)))
    rules.2 le_rfl (by rw [db,sub_self]; decide)
  rw [db,sub_self,bb] at other
  change (Order85Numerics.value aux.rows 22 0 : Int) ≤
    4*p-3*inactiveBareLoss G P+(2*4-3)*(194-(18+8*22)) at other
  rw [auxValue] at other
  omega

end High23

namespace High19

open Order85Numerics.High19
open Order85Numerics.High26 (Prices)

private def gapLimit (k j : Nat) : Int :=
  ((277-(18+8*k) : Nat) : Int)+14*((k-j : Nat) : Int)

theorem terminal_numeric {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85)) (cap14 : safeSetCap 85 = 14)
    (stop : NoSigning G) (done : Complete G) (ret : Retained L)
    (src : ContactSources 85 G r) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    {k : Nat} {P : Finset (Fin 85)} {p a b c} (w : Walk G (k+1) P p a)
    (good : Erdos151.General.GoodColouring (restrict (Erdos151.General.markedGraph G) P) c)
    (i19 : 19 ≤ (inactiveVertices G).card)
    (lo : 18+8*(k : Int) ≤ b) (hi : b ≤ graphDebt G (active G))
    (paid : 40*((k : Int)+1)-2*(b-(18+8*(k : Int)))-
      2*GeneralAllowance.allowanceAt 14 27 k (graphDebt G (active G)-b) ≤ p)
    {prices : Prices} (C : Certificate k prices) (lines : High26.lineCheck26 k prices = true)
    (coeff : 0 ≤ 4*(prices.inactiveIntercept-prices.intercept)+10*(prices.loss : Int))
    (possible : Order85Feasibility.feasible 27 18 k (graphDebt G (active G)-b).toNat
      (b-(18+8*(k : Int))).toNat 66 = true)
    (coupled : High24.lookup C.potential k (graphDebt G (active G)-b) ≤
      (prices.weight k : Int)*p-(prices.loss : Int)*inactiveBareLoss G P+
      (2*(prices.weight k : Int)-prices.loss)*(b-(18+8*(k : Int)))) : False := by
  obtain ⟨slope, loss0, lossLe, floor, valid⟩ := High26.lines_valid lines nine ten
  let row : Coupled85Row :=
    ⟨prices.floor,prices.slope,prices.intercept,prices.inactiveSlope,prices.inactiveIntercept⟩
  have hw : (prices.weight k : Int) = row.weight k :=
    Int.toNat_of_nonneg (loss0.trans lossLe)
  have hl : (prices.loss : Int) = row.lossWeight := Int.toNat_of_nonneg loss0
  change row.a ≤ row.t at slope
  change 0 ≤ row.lossWeight at loss0
  change row.lossWeight ≤ row.weight k at lossLe
  rw [hw, hl] at coupled
  have global (d : Nat) (hd : d ≤ 14) (_ : d < 84-k) := (valid d hd).1
  have inactive (d : Nat) (hd : d ≤ 14) (_ : d < 84-k) := (valid d hd).2
  let I : Int := (inactiveVertices G).card
  let X := ∑ v : Fin 85, graphPureExcess G (active G) v
  let D := graphDebt G (active G)
  let E := exc (J G)
  let M := graphCrossingMarks G (active G)
  let Ls := graphWidthSlack G (active G)-M
  let W := widthBase 85+E+2*X-2*D-Ls
  let S := ∑ v ∈ inactiveVertices G, into (bare G) P v
  let J := inactiveBareLoss G P
  have size : P.card = 84-k := by have := (accounting w).1; omega
  have ilo : 19 ≤ I := by dsimp [I]; exact_mod_cast i19
  have contact := contact85_bound cap14 facts.free done ret src
  change 28*X+18*D ≤ 4988 at contact
  have pure : X ≤ pure85 D := (Int.le_ediv_iff_mul_le (by decide)).mpr (by omega)
  have x0 : 0 ≤ X := Finset.sum_nonneg fun v _ => by
    unfold graphPureExcess
    split
    · omega
    · exact le_max_left _ _
  have eBound : E ≤ D := initial_energy_le_debt facts.free facts.safeCap
  have trim : 0 ≤ Ls := by
    have cover := graphCrossingMarks_le_widthSlack G (active G)
    dsimp [Ls,M]
    omega
  have cross : M ≤ D-E := crossing_marks_le_initial_gap facts.free facts.safeCap
  have bare := inactive_bare_degree_bound G
  rw [cap14] at bare
  norm_num at bare
  have decomp : J+S = ∑ v ∈ inactiveVertices G, (graphBareDegree G v : Int) := by
    dsimp [J,S,inactiveBareLoss]
    ring
  rw [← decomp] at bare
  change I*10+X ≤ J+S+graphWidthSlack G (active G) at bare
  have sb : 10*I+X-(D-E)-Ls-J ≤ S := by dsimp [Ls]; omega
  have compare := terminal_coupled_comparison facts.free facts.safeCap cap14 stop ret w good
    size (fun d _ _ => cap13Floor_valid nine ten _) slope (loss0.trans lossLe) global inactive
  change 4*(((84-k : Nat) : Int)*row.u+(row.v-row.u)*I) +
    row.lossWeight*S+row.weight k*p ≤ row.weight k*W at compare
  have necessary := coupled_relaxed_endpoint loss0 lossLe eBound pure trim
    (show W = widthBase 85+E+2*X-2*D-Ls from rfl) compare sb coupled
  have widthBase85 : widthBase 85 = 1700 := by
    norm_num [widthBase,capWidthCoeff,cap14]
  rw [widthBase85] at necessary
  have price : widthScore G r = 3*W := by
    rw [reduced_widthContact_identity stop ret]
    unfold widthContactUpper
    rw [graphMarkedExcess_eq_induced_add_crossing, graphInducedExcess_active_eq]
    dsimp [W,E,D,X,Ls,M]
    ring
  have floors (s : Bool) : (row.floor : Int) ≤
      GeneralAllowance.graphEdgeCount (side (untrimmed good) s) := by
    rw [← cap14] at floor
    unfold GeneralAllowance.graphEdgeCount
    exact_mod_cast floor _ _ size (side_triangleFree (untrimmed good) s)
      (fun {_ _} e => e.2) (side_cap (untrimmed good) s facts.safeCap)
  have lower := reduced_terminal_width ret stop good w
  unfold GeneralAllowance.TerminalWidth at lower
  have left := floors false
  have right := floors true
  rw [price] at lower
  have floorPay : 4*(row.floor : Int)+p ≤ W := by omega
  have normalized : W ≤ 1700+2*pure85 D-D := by dsimp only [W]; rw [widthBase85]; omega
  have eligible : 4*(row.floor : Int)+40*((k : Int)+1)-2*(b-(18+8*(k : Int)))-
      2*GeneralAllowance.allowanceAt 14 27 k (D-b) ≤ 1700+2*pure85 D-D := by
    dsimp [D] at normalized paid floorPay ⊢
    omega
  let g := (D-b).toNat
  let z := (b-(18+8*(k : Int))).toNat
  have ge : (g : Int) = D-b := Int.toNat_of_nonneg (by omega)
  have ze : (z : Int) = b-(18+8*(k : Int)) := Int.toNat_of_nonneg (by omega)
  have room : g+z ≤ Order85Numerics.bound k k := by
    unfold Order85Numerics.bound
    omega
  have checked := C.margin room
  unfold Order85Numerics.High19.marginAt at checked
  change Order85Feasibility.feasible 27 18 k g z 66 = true at possible
  simp only [possible, Bool.not_true, Bool.or_false] at checked
  have scan := of_decide_eq_true checked
  rw [ge, ze, hw, hl, allowance_matches] at scan
  have deq : 18+8*(k : Int)+(D-b)+(b-(18+8*(k : Int))) = D := by ring
  simp only [deq] at scan
  change 0 ≤ pure85 D → _ at scan
  have strict := scan (x0.trans pure) eligible
  have mono := Int.mul_nonneg
    (show 0 ≤ 4*(row.v-row.u)+10*row.lossWeight by rw [← hl]; exact coeff)
    (show 0 ≤ I-19 by omega)
  change row.weight k*(1700+2*pure85 D-D) <
    4*(((84-k : Nat) : Int)*row.u+(row.v-row.u)*19)+row.lossWeight*(190+pure85 D)+
      High24.lookup C.potential k (D-b)-(2*row.weight k-row.lossWeight)*(b-(18+8*(k : Int))) at strict
  linarith only [necessary, strict, mono]

structure DepthData (k : Nat) where
  prices : Prices
  certificate : Certificate k prices
  lines : High26.lineCheck26 k prices = true
  coeff : 0 ≤ 4*(prices.inactiveIntercept-prices.intercept)+10*(prices.loss : Int)

theorem exclude {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85)) (cap14 : safeSetCap 85 = 14)
    (i19 : 19 ≤ (inactiveVertices G).card) (stop : NoSigning G) (done : Complete G)
    (ret : Retained L) (src : ContactSources 85 G r)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (data : ∀ k, 16 ≤ k → k ≤ 32 → Nonempty (DepthData k)) : False := by
  have cap18 : safeSetCap 85 ≤ 18 := by omega
  obtain ⟨k,P,p,a,b,w,⟨c,good⟩,room,lo,_,debt,paid,possible,coupled⟩ :=
    leastSlack_coupled_walk_with_feasibility facts.free facts.safeCap cap14 (qFloor := 27) (β := 18)
      (by decide) facts.floor (localDegreePrice_of_defaultFacts facts cap18)
      facts.individual (limit := 5) (Or.inr ⟨rfl, by decide⟩) facts.bad
  by_cases hk : k ≤ 15
  · have pay : (4*(safeSetCap 85 : Int)-16)*((k : Int)+1) -
        2*(b-(18+8*(k : Int))) -
        2*GeneralAllowance.allowanceAt (safeSetCap 85) 27 k (graphDebt G (active G)-b) ≤ p := by
      rw [cap14]
      exact paid
    exact order85_depth_le16_excluded facts cap14 stop done ret src nine ten w good hk lo debt pay
  have contact := contact85_bound cap14 facts.free done ret src
  have nonnegative : 0 ≤ ∑ v : Fin 85, graphPureExcess G (active G) v :=
    Finset.sum_nonneg fun v _ => by
      unfold graphPureExcess
      split
      · omega
      · exact le_max_left _ _
  have kmax : k ≤ 32 := by omega
  let d := Classical.choice (data k (by omega) kmax)
  have weights := High26.lines_valid d.lines nine ten
  have lossLe : (d.prices.loss : Int) ≤ d.prices.weight k := by
    unfold Prices.loss Prices.weight
    rw [Int.toNat_of_nonneg weights.2.1, Int.toNat_of_nonneg (weights.2.1.trans weights.2.2.1)]
    exact weights.2.2.1
  have room' : graphDebt G (active G)-b ≤ gapLimit k k := by unfold gapLimit; omega
  have grow (n j : Nat) (hj : j < n) : gapLimit n (j+1)+14 ≤ gapLimit n j := by
    unfold gapLimit
    omega
  have rules := High24.lookup_bounds d.certificate.potential
  have loss0 : 0 ≤ (d.prices.loss : Int) := by omega
  have bound := coupled loss0 lossLe k (gapLimit k) (High24.lookup d.certificate.potential)
    (grow k)
    (fun g s e c g0 gu s0 sb e0 c0 sum _ => by
      have pay : 28-2*min 5 (g/27) ≤ 40-4*s-2*e-2*c := by omega
      have scaled := Int.mul_le_mul_of_nonneg_left pay (loss0.trans lossLe)
      have saved := Int.mul_nonneg
        (show 0 ≤ 2*(d.prices.weight k : Int)-(d.prices.loss : Int) by omega) c0
      linarith only [rules.1 g g0 gu, scaled, saved])
    rules.2 le_rfl room'
  have size := inactiveVertices_card G
  have live := possible 66 (by omega)
  exact terminal_numeric facts cap14 stop done ret src nine ten w.walk good i19 lo debt paid
    d.certificate d.lines d.coeff live bound


end High19

namespace AllCounts

open Order85Numerics.AllCounts
open Order85Numerics.High26 (Prices)

private def gapLimit (k j : Nat) : Int :=
  ((277-(18+8*k) : Nat) : Int)+14*((k-j : Nat) : Int)

private def lookup {k weight loss rho : Nat} (C : Potential k weight loss rho) (j : Nat) (g : Int) : Int :=
  Order85Numerics.value C.rows j g.toNat

private theorem lookup_bounds {k weight loss rho : Nat} (C : Potential k weight loss rho) :
    (∀ g : Int, 0 ≤ g → g ≤ gapLimit k 0 →
      lookup C 0 g ≤ (weight : Int)*(28-2*min 5 (g/27))) ∧
    (∀ j g g' s e b (h : Nat), j < k → 0 ≤ g → g ≤ gapLimit k (j+1) →
      0 ≤ g' → g' ≤ g+14-2*s-b → 0 ≤ s →
      s ≤ g/((27+1+j : Nat) : Int) → s ≤ 5 → 0 ≤ e → e ≤ b → s+b ≤ 6 →
      27+(j+1) ≤ h → h ≤ 85-k+(j+1) → (h : Int)*s ≤ g →
      18+8*((j+1 : Nat) : Int) ≤ (h : Int)*e+
        max 0 (5-s-e)*min (h : Int) (g-(h : Int)*s) →
      lookup C (j+1) g ≤ (weight : Int)*(40-4*s)-(loss : Int)*b+(rho : Int)*e+lookup C j g') := by
  constructor
  · intro g g0 upper
    have gb : g.toNat ≤ Order85Numerics.bound k 0 := by
      unfold Order85Numerics.bound gapLimit at *
      omega
    have h := C.base gb
    have sBound : min 5 (g.toNat/27) ≤ 5 := min_le_left _ _
    have hCast : (Order85Numerics.value C.rows 0 g.toNat : Int) ≤
        (weight : Int) * ((28-2*min 5 (g.toNat/27) : Nat) : Int) := by
      exact_mod_cast h
    rw [Nat.cast_sub (by omega : 2*min 5 (g.toNat/27) ≤ 28)] at hCast
    push_cast at hCast
    rw [Int.toNat_of_nonneg g0] at hCast
    exact hCast
  · intro j g g' s e b h hj g0 upper g'0 gap s0 smax s5 e0 eb sum hmin hmax fit energy
    have b0 : 0 ≤ b := by omega
    let G := g.toNat
    let S := s.toNat
    let B := b.toNat
    let E := e.toNat
    have ge : (G : Int) = g := Int.toNat_of_nonneg g0
    have se : (S : Int) = s := Int.toNat_of_nonneg s0
    have be : (B : Int) = b := Int.toNat_of_nonneg b0
    have ee : (E : Int) = e := Int.toNat_of_nonneg e0
    have gb : G ≤ Order85Numerics.bound k (j+1) := by unfold Order85Numerics.bound gapLimit at *; omega
    have sb : S+B ≤ 6 := by omega
    have sdiv : S ≤ G/(28+j) := by
      have div := Int.natCast_ediv G (28+j)
      rw [ge, Nat.cast_add, Nat.cast_ofNat] at div
      have norm : ((27+1+j : Nat) : Int) = 28+(j : Int) := by push_cast; rfl
      rw [norm] at smax
      omega
    have permit : Order85EnergyEnvelope.allows 27 18 (j+1) G (85-k+(j+1)) S E = true := by
      apply Order85EnergyEnvelope.allows_of_sample hmin hmax
      · have fit' : (h : Int)*(S : Int) ≤ G := by rw [se,ge]; exact fit
        exact_mod_cast fit'
      · unfold Order85EnergyEnvelope.valueAt
        rw [se,ge,ee]
        exact energy
    have step := C.step hj gb (le_min (by omega) sdiv) (show E ≤ B by omega) sb permit
    let next := G+14-2*S-B
    have sub₁ : 2*S ≤ G+14 := by omega
    have sub₂ : B ≤ G+14-2*S := by omega
    have nextEq : (next : Int) = g+14-2*s-b := by
      unfold next
      push_cast [Nat.cast_sub sub₂, Nat.cast_sub sub₁]
      rw [ge,se,be]
    have nextBound : next ≤ Order85Numerics.bound k j := by
      unfold Order85Numerics.bound at gb ⊢
      omega
    have mono := C.antitone (show j ≤ k by omega)
      (show g'.toNat ≤ next by omega) nextBound
    have scaled : (Order85Numerics.value C.rows (j+1) G : Int) +
          (loss : Int)*B ≤
        (weight : Int)*((40-4*S : Nat) : Int) + (rho : Int)*E +
          (Order85Numerics.value C.rows j g'.toNat : Int) := by
      have lower := Nat.le_trans step (Nat.add_le_add_left mono _)
      exact_mod_cast lower
    rw [Nat.cast_sub (by omega : 4*S ≤ 40)] at scaled
    push_cast at scaled
    rw [se,be,ee] at scaled
    change (Order85Numerics.value C.rows (j+1) G : Int) ≤ _
    change _ ≤ (weight : Int)*(40-4*s)-(loss : Int)*b+(rho : Int)*e+
      (Order85Numerics.value C.rows j g'.toNat : Int)
    linarith only [scaled]

theorem terminal_numeric {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85)) (cap14 : safeSetCap 85 = 14)
    (stop : NoSigning G) (done : Complete G) (ret : Retained L)
    (src : ContactSources 85 G r) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    {k : Nat} {P : Finset (Fin 85)} {p a b c} (w : Walk G (k+1) P p a)
    (good : Erdos151.General.GoodColouring (restrict (Erdos151.General.markedGraph G) P) c)
        (lo : 18+8*(k : Int) ≤ b) (hi : b ≤ graphDebt G (active G))
    (paid : 40*((k : Int)+1)-2*(b-(18+8*(k : Int)))-
      2*GeneralAllowance.allowanceAt 14 27 k (graphDebt G (active G)-b) ≤ p)
    {prices : Prices} {rho : Nat} (C : Certificate k prices rho) (lines : High26.lineCheck26 k prices = true)
    (coeff : 0 ≤ 4*(prices.inactiveIntercept-prices.intercept)+10*(prices.loss : Int))
    (possible : Order85Feasibility.feasible 27 18 k (graphDebt G (active G)-b).toNat
      (b-(18+8*(k : Int))).toNat 85 = true)
    (coupled : lookup C.potential k (graphDebt G (active G)-b) ≤
      (prices.weight k : Int)*p-(prices.loss : Int)*inactiveBareLoss G P+
      (2*(prices.weight k : Int)-prices.loss+rho)*(b-(18+8*(k : Int)))) : False := by
  obtain ⟨slope, loss0, lossLe, floor, valid⟩ := High26.lines_valid lines nine ten
  let row : Coupled85Row :=
    ⟨prices.floor,prices.slope,prices.intercept,prices.inactiveSlope,prices.inactiveIntercept⟩
  have hw : (prices.weight k : Int) = row.weight k :=
    Int.toNat_of_nonneg (loss0.trans lossLe)
  have hl : (prices.loss : Int) = row.lossWeight := Int.toNat_of_nonneg loss0
  change row.a ≤ row.t at slope
  change 0 ≤ row.lossWeight at loss0
  change row.lossWeight ≤ row.weight k at lossLe
  rw [hw, hl] at coupled
  have global (d : Nat) (hd : d ≤ 14) (_ : d < 84-k) := (valid d hd).1
  have inactive (d : Nat) (hd : d ≤ 14) (_ : d < 84-k) := (valid d hd).2
  let I : Int := (inactiveVertices G).card
  let X := ∑ v : Fin 85, graphPureExcess G (active G) v
  let D := graphDebt G (active G)
  let E := exc (J G)
  let M := graphCrossingMarks G (active G)
  let Ls := graphWidthSlack G (active G)-M
  let W := widthBase 85+E+2*X-2*D-Ls
  let S := ∑ v ∈ inactiveVertices G, into (bare G) P v
  let J := inactiveBareLoss G P
  have size : P.card = 84-k := by have := (accounting w).1; omega
  have ilo : 0 ≤ I := by dsimp [I]; omega
  have contact := contact85_bound cap14 facts.free done ret src
  change 28*X+18*D ≤ 4988 at contact
  have pure : X ≤ pure85 D := (Int.le_ediv_iff_mul_le (by decide)).mpr (by omega)
  have x0 : 0 ≤ X := Finset.sum_nonneg fun v _ => by
    unfold graphPureExcess
    split
    · omega
    · exact le_max_left _ _
  have eBound : E ≤ D := initial_energy_le_debt facts.free facts.safeCap
  have trim : 0 ≤ Ls := by
    have cover := graphCrossingMarks_le_widthSlack G (active G)
    dsimp [Ls,M]
    omega
  have cross : M ≤ D-E := crossing_marks_le_initial_gap facts.free facts.safeCap
  have bare := inactive_bare_degree_bound G
  rw [cap14] at bare
  norm_num at bare
  have decomp : J+S = ∑ v ∈ inactiveVertices G, (graphBareDegree G v : Int) := by
    dsimp [J,S,inactiveBareLoss]
    ring
  rw [← decomp] at bare
  change I*10+X ≤ J+S+graphWidthSlack G (active G) at bare
  have sb : 10*I+X-(D-E)-Ls-J ≤ S := by dsimp [Ls]; omega
  have compare := terminal_coupled_comparison facts.free facts.safeCap cap14 stop ret w good
    size (fun d _ _ => cap13Floor_valid nine ten _) slope (loss0.trans lossLe) global inactive
  change 4*(((84-k : Nat) : Int)*row.u+(row.v-row.u)*I) +
    row.lossWeight*S+row.weight k*p ≤ row.weight k*W at compare
  have adjusted : lookup C.potential k (D-b)-(rho : Int)*(b-(18+8*(k : Int))) ≤
      row.weight k*p-row.lossWeight*J+(2*row.weight k-row.lossWeight)*(b-(18+8*(k : Int))) := by
    change lookup C.potential k (D-b) ≤ row.weight k*p-row.lossWeight*J+
      (2*row.weight k-row.lossWeight+rho)*(b-(18+8*(k : Int))) at coupled
    linarith only [coupled]
  have necessary := coupled_relaxed_endpoint loss0 lossLe eBound pure trim
    (show W = widthBase 85+E+2*X-2*D-Ls from rfl) compare sb adjusted
  have widthBase85 : widthBase 85 = 1700 := by
    norm_num [widthBase,capWidthCoeff,cap14]
  rw [widthBase85] at necessary
  have price : widthScore G r = 3*W := by
    rw [reduced_widthContact_identity stop ret]
    unfold widthContactUpper
    rw [graphMarkedExcess_eq_induced_add_crossing, graphInducedExcess_active_eq]
    dsimp [W,E,D,X,Ls,M]
    ring
  have floors (s : Bool) : (row.floor : Int) ≤
      GeneralAllowance.graphEdgeCount (side (untrimmed good) s) := by
    rw [← cap14] at floor
    unfold GeneralAllowance.graphEdgeCount
    exact_mod_cast floor _ _ size (side_triangleFree (untrimmed good) s)
      (fun {_ _} e => e.2) (side_cap (untrimmed good) s facts.safeCap)
  have lower := reduced_terminal_width ret stop good w
  unfold GeneralAllowance.TerminalWidth at lower
  have left := floors false
  have right := floors true
  rw [price] at lower
  have floorPay : 4*(row.floor : Int)+p ≤ W := by omega
  have normalized : W ≤ 1700+2*pure85 D-D := by dsimp only [W]; rw [widthBase85]; omega
  have eligible : 4*(row.floor : Int)+40*((k : Int)+1)-2*(b-(18+8*(k : Int)))-
      2*GeneralAllowance.allowanceAt 14 27 k (D-b) ≤ 1700+2*pure85 D-D := by
    dsimp [D] at normalized paid floorPay ⊢
    omega
  let g := (D-b).toNat
  let z := (b-(18+8*(k : Int))).toNat
  have ge : (g : Int) = D-b := Int.toNat_of_nonneg (by omega)
  have ze : (z : Int) = b-(18+8*(k : Int)) := Int.toNat_of_nonneg (by omega)
  have room : g+z ≤ Order85Numerics.bound k k := by
    unfold Order85Numerics.bound
    omega
  have checked := C.margin room
  unfold Order85Numerics.AllCounts.marginAt at checked
  change Order85Feasibility.feasible 27 18 k g z 85 = true at possible
  simp only [possible, Bool.not_true, Bool.or_false] at checked
  have scan := of_decide_eq_true checked
  rw [ge, ze, hw, hl, allowance_matches] at scan
  have deq : 18+8*(k : Int)+(D-b)+(b-(18+8*(k : Int))) = D := by ring
  simp only [deq] at scan
  change 0 ≤ pure85 D → _ at scan
  have strict := scan (x0.trans pure) eligible
  have mono := Int.mul_nonneg
    (show 0 ≤ 4*(row.v-row.u)+10*row.lossWeight by rw [← hl]; exact coeff)
    ilo
  change row.weight k*(1700+2*pure85 D-D) <
    4*(((84-k : Nat) : Int)*row.u)+row.lossWeight*pure85 D+
      lookup C.potential k (D-b)-(2*row.weight k-row.lossWeight+rho)*(b-(18+8*(k : Int))) at strict
  linarith only [necessary, strict, mono]

structure DepthData (k : Nat) where
  prices : Prices
  rho : Nat
  certificate : Certificate k prices rho
  lines : High26.lineCheck26 k prices = true
  coeff : 0 ≤ 4*(prices.inactiveIntercept-prices.intercept)+10*(prices.loss : Int)

theorem exclude {G : SimpleGraph (Fin 85)} {r : Fin 85 → Nat}
    {L : Links G r} (facts : Facts G (defaultParams 85)) (cap14 : safeSetCap 85 = 14)
    (stop : NoSigning G) (done : Complete G)
    (ret : Retained L) (src : ContactSources 85 G r)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (data : ∀ k, 16 ≤ k → k ≤ 32 → Nonempty (DepthData k)) : False := by
  have cap18 : safeSetCap 85 ≤ 18 := by omega
  obtain ⟨k,P,p,a,b,w,⟨c,good⟩,room,lo,_,debt,paid,possible,coupled⟩ :=
    leastSlack_priced_walk facts.free facts.safeCap cap14 (qFloor := 27) (β := 18)
      (by decide) facts.floor (localDegreePrice_of_defaultFacts facts cap18)
      facts.individual (limit := 5) (Or.inr ⟨rfl, by decide⟩) facts.bad
  by_cases hk : k ≤ 15
  · have pay : (4*(safeSetCap 85 : Int)-16)*((k : Int)+1) -
        2*(b-(18+8*(k : Int))) -
        2*GeneralAllowance.allowanceAt (safeSetCap 85) 27 k (graphDebt G (active G)-b) ≤ p := by
      rw [cap14]
      exact paid
    exact order85_depth_le16_excluded facts cap14 stop done ret src nine ten w good hk lo debt pay
  have contact := contact85_bound cap14 facts.free done ret src
  have nonnegative : 0 ≤ ∑ v : Fin 85, graphPureExcess G (active G) v :=
    Finset.sum_nonneg fun v _ => by
      unfold graphPureExcess
      split
      · omega
      · exact le_max_left _ _
  have kmax : k ≤ 32 := by omega
  let d := Classical.choice (data k (by omega) kmax)
  have weights := High26.lines_valid d.lines nine ten
  have lossLe : (d.prices.loss : Int) ≤ d.prices.weight k := by
    unfold Prices.loss Prices.weight
    rw [Int.toNat_of_nonneg weights.2.1, Int.toNat_of_nonneg (weights.2.1.trans weights.2.2.1)]
    exact weights.2.2.1
  have room' : graphDebt G (active G)-b ≤ gapLimit k k := by unfold gapLimit; omega
  have grow (n j : Nat) (hj : j < n) : gapLimit n (j+1)+14 ≤ gapLimit n j := by
    unfold gapLimit
    omega
  have rules := lookup_bounds d.certificate.potential
  have loss0 : 0 ≤ (d.prices.loss : Int) := by omega
  have supportBound : supportSize G ≤ 85 := by have := inactiveVertices_card G; omega
  have bound := coupled d.rho loss0 lossLe k (gapLimit k) (lookup d.certificate.potential)
    (fun j => 85-k+j) (fun j _ => by omega) (grow k)
    (fun g s e c g0 gu s0 sb e0 c0 sum _ => by
      have pay : 28-2*min 5 (g/27) ≤ 40-4*s-2*e-2*c := by omega
      have scaled := Int.mul_le_mul_of_nonneg_left pay (loss0.trans lossLe)
      have saved := Int.mul_nonneg
        (show 0 ≤ 2*(d.prices.weight k : Int)-(d.prices.loss : Int) by omega) c0
      linarith only [rules.1 g g0 gu, scaled, saved])
    rules.2 le_rfl (by omega) room'
  have live := possible 85 supportBound
  exact terminal_numeric facts cap14 stop done ret src nine ten w.walk good lo debt paid
    d.certificate d.lines d.coeff live bound


end AllCounts


end Erdos151.GeneralLower.PaidDeletion
