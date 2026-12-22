import Order67ThirteenHighTenExteriorTerminalLedgerTerra

/-! Row charge with the actual omitted bare edge, rather than a proxy. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open scoped Classical

theorem eight_exterior_row_actual_miss {G : SimpleGraph (Fin 67)}
    {H P K J : Finset (Fin 67)} {q w : Fin 67}
    (hInd : G.IsIndepSet (↑P : Set (Fin 67)))
    (hq : q ∈ P) (hKJ : K ⊆ J)
    (hInsert : H \ P = insert w K) :
    bareContacts G H q - 2 ≤ bareContacts G J q - 2 + (if Bare G q w then 1 else 0) := by
  let R := H.filter (Bare G q)
  have hR : R ⊆ H \ P := by
    intro z hz
    obtain ⟨hzH,hzB⟩ := mem_filter.mp hz
    exact mem_sdiff.mpr ⟨hzH,fun hzP => hInd hq hzP hzB.1.ne hzB.1⟩
  by_cases hw : Bare G q w
  · have hSub : R ⊆ insert w (J.filter (Bare G q)) := by
      intro z hz
      have hzA := hR hz
      rw [hInsert] at hzA
      rcases mem_insert.mp hzA with rfl | hzK
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.mpr ⟨hKJ hzK,(mem_filter.mp hz).2⟩)
    have hCard := card_le_card hSub
    have hIns := card_insert_le w (J.filter (Bare G q))
    simp only [if_pos hw]
    change R.card-2 ≤ (J.filter (Bare G q)).card-2+1
    omega
  · have hSub : R ⊆ J.filter (Bare G q) := by
      intro z hz
      have hzA := hR hz
      rw [hInsert] at hzA
      rcases mem_insert.mp hzA with h | hzK
      · subst z
        exact False.elim (hw (mem_filter.mp hz).2)
      · exact mem_filter.mpr ⟨hKJ hzK,(mem_filter.mp hz).2⟩
    have hCard := card_le_card hSub
    simp only [if_neg hw,add_zero]
    change R.card-2 ≤ (J.filter (Bare G q)).card-2
    omega

#print axioms eight_exterior_row_actual_miss
end Erdos151.Order67.RankTenJoint
