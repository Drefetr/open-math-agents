import Order67ThirteenHighTenRank23SharedNeighborTerra

/-! A shared degree-three row has another selected high neighbour. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open scoped Classical

theorem shared_three_row_has_selected_neighbour {G : SimpleGraph (Fin 67)}
    {H P Q K : Finset (Fin 67)} {x w : Fin 67}
    (hInd : G.IsIndepSet P) (hQP : Q⊆P) (hInsert : H \ P=insert w K)
    (hd : ∀ q∈Q,bareContacts G H q=3)
    (hShared : 1≤(Q.filter fun q => Bare G q w).card) :
    ∃ q∈Q, ∃ z∈K.erase x, Bare G q w ∧ Bare G q z := by
  obtain ⟨q,hq⟩ := card_pos.mp (show 0<(Q.filter fun q => Bare G q w).card by omega)
  obtain ⟨hqQ,hqw⟩ := mem_filter.mp hq
  by_contra hn
  have hSub : H.filter (Bare G q) ⊆ ({x,w} : Finset (Fin 67)) := by
    intro v hv
    obtain ⟨hvH,hvB⟩ := mem_filter.mp hv
    have hvP : v∉P := fun hvP => hInd (hQP hqQ) hvP hvB.1.ne hvB.1
    have hvA : v∈H \ P := mem_sdiff.mpr ⟨hvH,hvP⟩
    rw [hInsert] at hvA
    rcases mem_insert.mp hvA with rfl | hvK
    · simp
    · by_cases hvx : v=x
      · simp [hvx]
      · exact False.elim (hn ⟨q,hqQ,v,mem_erase.mpr ⟨hvx,hvK⟩,hqw,hvB⟩)
  have hCard := card_le_card hSub
  have hTwo : ({x,w} : Finset (Fin 67)).card≤2 := by
    have hh := card_insert_le x ({w} : Finset (Fin 67))
    simpa using hh
  have hh := hd q hqQ
  change (H.filter (Bare G q)).card=3 at hh
  omega

#print axioms shared_three_row_has_selected_neighbour
end Erdos151.Order67.RankTenJoint
