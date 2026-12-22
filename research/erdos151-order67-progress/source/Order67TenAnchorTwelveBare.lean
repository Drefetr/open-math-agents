import Order67TenAnchorResidueBudget
import Order67TenResidueGraphLabels

/-! Transfer the bare-degree bound to the actual twelve-vertex residue. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem ten_anchor_twelve_ambient_bare_degree_le_two {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 10)
    (hR : (residue (G := G) I).card = 12)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 26)
    {x : Fin 67} (hx : x ∈ residue (G := G) I) :
    ((residue (G := G) I).filter (Bare G x)).card ≤ 2 := by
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
      intro v hv w hw hne hvw
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hv
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hw
      exact hV hi hj (fun h => hne (congrArg f h)) hvw
    have hSub : V.map f ⊆ R := by
      intro v hv
      obtain ⟨i, _, rfl⟩ := mem_map.mp hv
      exact (e i).property
    simpa only [card_map] using ten_anchor_residue_independent_bound hNo14 hI hSize hSub hMap
  let i := e.symm ⟨x, hx⟩
  have hIndex (v : Fin 67) (hv : v ∈ R) : f (e.symm ⟨v, hv⟩) = v := by
    change (e (e.symm ⟨v, hv⟩)).val = v
    simp
  have hi : f i = x := hIndex x hx
  let V := univ.filter fun j : Fin 12 => Bare G x (f j)
  have hV : V.map f = R.filter (Bare G x) := by
    ext y
    constructor
    · intro hy
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact mem_filter.mpr ⟨(e j).property, (mem_filter.mp hj).2⟩
    · intro hy
      obtain ⟨hyR, hyBare⟩ := mem_filter.mp hy
      let j := e.symm ⟨y, hyR⟩
      have hj : f j = y := hIndex y hyR
      exact mem_map.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj.symm ▸ hyBare⟩, hj⟩
  have hSub : V ⊆ univ.filter (Bare B i) := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, bare_comap (hi.symm ▸ (mem_filter.mp hj).2)⟩
  have hBound := twelve_residue_bare_degree_le_two hClique hInd hEdges' i
  change (univ.filter (Bare B i)).card ≤ 2 at hBound
  change (R.filter (Bare G x)).card ≤ 2
  rw [← hV, card_map]
  exact (card_le_card hSub).trans hBound

end Erdos151.Order67
