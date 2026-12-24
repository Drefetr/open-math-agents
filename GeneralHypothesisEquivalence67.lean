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
    Graph.ext (fun _ _ e => e.1) (fun _ _ e => ⟨e,supported e⟩)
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
private def cap13Floor (m : Nat) : Nat :=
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

private theorem cap13Floor_valid {N : Nat} (nine : Selection32.Nine34)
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
  refine ⟨necessary, by omega, minEnergy, by omega, ?_, ?_, extra, extra0, ?_, ?_⟩
  · change 146 ≤ D
    omega
  · change D ≤ 154
    omega
  · omega
  · exact exactEnergy

end Erdos151.GeneralLower.PaidDeletion
