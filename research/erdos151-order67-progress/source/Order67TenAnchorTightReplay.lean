import Order67TenAnchorResidueBudget
import Order67TenResidueExclusion

/-! Apply the twelve-vertex residue refutations to an actual ambient residue. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor
open Std.Tactic.BVDecide.LRAT

/-- An edge-tight twelve-vertex residue has at most five bare endpoints. -/
abbrev TenResidueBareBound : Prop :=
  ∀ (B : SimpleGraph (Fin 12)) [DecidableRel B.Adj], B.CliqueFree 4 →
    (∀ V : Finset (Fin 12), B.IsIndepSet V → V.card ≤ 3) →
    B.edgeFinset.card = 26 → (bareIncidentVertices B).card ≤ 5

theorem ten_residue_bare_bound_of_checked_traces (traces : Bool → Nat → Array IntAction)
    (hChecked : ∀ paths code, code ∈ tenResidueBaseCodes paths →
      check (traces paths code) (TenResidueFormula.fixedBaseFormula paths (residueBaseAdj code))) :
    TenResidueBareBound :=
  ten_residue_bare_incident_card_le_five_of_checked_traces traces hChecked

open Classical in
/-- Six residue vertices incident to ambient bare edges suffice for the
checked contradiction, since each such edge remains bare on restriction. -/
theorem ten_anchor_twelve_residue_excluded_of_bare_bound
    {G : SimpleGraph (Fin 67)} {I U : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 10)
    (hR : (residue (G := G) I).card = 12)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 26)
    (hU : U ⊆ residue (G := G) I) (hMany : 6 ≤ U.card)
    (hBare : ∀ x ∈ U, ∃ y ∈ residue (G := G) I, Bare G x y)
    (hBound : TenResidueBareBound) : False := by
  classical
  let R := residue (G := G) I
  let e : Fin 12 ≃ R := (Fintype.equivFinOfCardEq (by simpa [R] using hR)).symm
  let f : Fin 12 ↪ Fin 67 := e.toEmbedding.trans (Function.Embedding.subtype _)
  let B := G.comap f
  have hIso : B ≃g G.induce (R : Set (Fin 67)) := by
    change (G.induce (R : Set (Fin 67))).comap e ≃g G.induce (R : Set (Fin 67))
    exact Iso.comap e (G.induce (R : Set (Fin 67)))
  have hEdges' : B.edgeFinset.card = 26 := hIso.card_edgeFinset_eq.trans hEdges
  have hClique : B.CliqueFree 4 := hG.comap (SimpleGraph.Embedding.comap f G).isContained
  have hInd (V : Finset (Fin 12)) (hV : B.IsIndepSet V) : V.card ≤ 3 := by
    have hMap : G.IsIndepSet (V.map f) := by
      intro x hx y hy hne hxy
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact hV hi hj (fun h => hne (congrArg f h)) hxy
    have hSub : V.map f ⊆ R := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact (e i).property
    simpa only [card_map] using ten_anchor_residue_independent_bound hNo14 hI hSize hSub hMap
  have hIndex (v : Fin 67) (hv : v ∈ R) : f (e.symm ⟨v, hv⟩) = v := by
    change (e (e.symm ⟨v, hv⟩)).val = v
    simp
  let S := univ.filter fun i : Fin 12 => f i ∈ U
  have hS : S.map f = U := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp hi).2
    · intro hx
      let i := e.symm ⟨x, hU hx⟩
      have he : f i = x := hIndex x (hU hx)
      exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, he.symm ▸ hx⟩, he⟩
  have hSub : S ⊆ bareIncidentVertices B := by
    intro i hi
    obtain ⟨y, hy, hb⟩ := hBare (f i) (mem_filter.mp hi).2
    let j := e.symm ⟨y, hy⟩
    have he : f j = y := hIndex y hy
    exact mem_filter.mpr ⟨mem_univ _, j, bare_comap (he.symm ▸ hb)⟩
  have hCard : S.card = U.card := (card_map f).symm.trans (congrArg card hS)
  have hUpper := hBound B hClique hInd hEdges'
  have hLower := card_le_card hSub
  omega

open Classical in
theorem ten_anchor_twelve_residue_excluded_of_ambient_bare_incidence
    {G : SimpleGraph (Fin 67)} {I U : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 10)
    (hR : (residue (G := G) I).card = 12)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 26)
    (hU : U ⊆ residue (G := G) I) (hMany : 6 ≤ U.card)
    (hBare : ∀ x ∈ U, ∃ y ∈ residue (G := G) I, Bare G x y)
    (traces : Bool → Nat → Array IntAction)
    (hChecked : ∀ paths code, code ∈ tenResidueBaseCodes paths →
      check (traces paths code) (TenResidueFormula.fixedBaseFormula paths (residueBaseAdj code))) : False :=
  ten_anchor_twelve_residue_excluded_of_bare_bound hG hNo14 hI hSize hR hEdges hU hMany hBare
    (ten_residue_bare_bound_of_checked_traces traces hChecked)

end Erdos151.Order67
