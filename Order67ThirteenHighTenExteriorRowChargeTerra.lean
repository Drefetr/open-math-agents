import Order67ThirteenHighTenExteriorTerminalLedgerTerra

/-! Pointwise high-row excess for an actual four-high terminal. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open scoped Classical

theorem eight_exterior_row_charge {G : SimpleGraph (Fin 67)}
    {H P K J : Finset (Fin 67)} {q w : Fin 67}
    (hP : P ⊆ H) (hExt : (H \ P).card = 5)
    (hInd : G.IsIndepSet (↑P : Set (Fin 67)))
    (hq : q ∈ P) (hK : K ⊆ H \ P) (hKJ : K ⊆ J)
    (hInsert : H \ P = insert w K) :
    bareContacts G H q - 2 - (if bareContacts G H q + bareContacts G K w ≤ 5 then 1 else 0)
      ≤ bareContacts G J q - 2 := by
  let A := H \ P
  let R := H.filter (Bare G q)
  have hR : R ⊆ A := by
    intro z hz
    obtain ⟨hzH,hzB⟩ := mem_filter.mp hz
    exact mem_sdiff.mpr ⟨hzH,fun hzP => hInd hq hzP hzB.1.ne hzB.1⟩
  have hU := card_le_card (union_subset hR hK)
  have hPart := card_union_add_card_inter R K
  have hCross : (R ∩ K).card ≤ bareContacts G J q := by
    apply card_le_card
    intro z hz
    exact mem_filter.mpr ⟨hKJ (mem_inter.mp hz).2,(mem_filter.mp (mem_inter.mp hz).1).2⟩
  have hK4 : 4 ≤ K.card := by
    have hCard := card_insert_le w K
    rw [hInsert] at hExt
    omega
  have hLoose : bareContacts G H q ≤ bareContacts G J q + 1 := by
    change R.card ≤ bareContacts G J q + 1
    change A.card = 5 at hExt
    omega
  by_cases hsmall : bareContacts G H q + bareContacts G K w ≤ 5
  · simp only [if_pos hsmall]
    omega
  · have hNo : ¬ G.Adj q w := by
      intro he
      exact hsmall (eight_exterior_adjacent_contact_bound hP hExt hInd hq hK he)
    have hSub : R ⊆ K := by
      intro z hz
      have hzA := hR hz
      change z ∈ H \ P at hzA
      rw [hInsert] at hzA
      rcases mem_insert.mp hzA with h | h
      · subst z
        exact False.elim (hNo (mem_filter.mp hz).2.1)
      · exact h
    have hStrong : bareContacts G H q ≤ bareContacts G J q := by
      apply card_le_card
      intro z hz
      exact mem_filter.mpr ⟨hKJ (hSub hz),(mem_filter.mp hz).2⟩
    simp only [if_neg hsmall]
    omega

#print axioms eight_exterior_row_charge
end Erdos151.Order67.RankTenJoint
