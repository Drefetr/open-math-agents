import Order67ThirteenHighTenEightExcessProbe

/-! Exterior-contact inequalities for the rank-ten eight-spoke terminal. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open scoped Classical

theorem eight_exterior_adjacent_contact_bound {G : SimpleGraph (Fin 67)}
    {H P K : Finset (Fin 67)} {q w : Fin 67}
    (hP : P ⊆ H) (hExt : (H \ P).card = 5)
    (hInd : G.IsIndepSet (↑P : Set (Fin 67)))
    (hq : q ∈ P) (hK : K ⊆ H \ P) (hqw : G.Adj q w) :
    bareContacts G H q + bareContacts G K w ≤ 5 := by
  let A := H \ P
  let R := H.filter (Bare G q)
  let T := A.filter (Bare G w)
  have hR : R ⊆ A := by
    intro z hz
    obtain ⟨hzH,hzB⟩ := mem_filter.mp hz
    exact mem_sdiff.mpr ⟨hzH, fun hzP => hInd hq hzP hzB.1.ne hzB.1⟩
  have hT : T ⊆ A := filter_subset _ _
  have hDis : Disjoint R T := by
    have h := disjoint_bare_neighbor_filters_of_adj (U := H) hqw
    exact h.mono_right (fun z hz => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩)
  have hUnion := card_le_card (union_subset hR hT)
  rw [card_union_of_disjoint hDis] at hUnion
  have hTK : bareContacts G K w ≤ T.card := by
    apply card_le_card
    intro z hz
    obtain ⟨hzK,hzB⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hK hzK,hzB⟩
  change R.card + bareContacts G K w ≤ 5
  change A.card = 5 at hExt
  omega

#print axioms eight_exterior_adjacent_contact_bound
end Erdos151.Order67.RankTenJoint
