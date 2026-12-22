import Order67ThirteenHighTenMAtMostTwoNoSelectedRootLowRound4
/-! A pinned terminal shares at most one low vertex with the original maximum row. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_root_pinned_terminal_low_overlap_le_one_round4
    {K J : Finset (Fin 67)} {v z w : Fin 67}
    (hOthers : ∀ x ∉ K, x ≠ v → bareContacts G K x ≤ 2)
    (hzK : z ∉ K) (hzv : z ≠ v) (hwK : w ∈ K) (hwH : w ∈ H) (hzw : Bare G z w)
    (hJLow : (J \ H).card = 5) (hJContact : 5 ≤ bareContacts G (J \ H) z) :
    ((J \ H) ∩ K).card ≤ 1 := by
  let L := (J \ H) ∩ K
  have hFilter : (J \ H).filter (Bare G z) = J \ H := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    change (J \ H).card ≤ bareContacts G (J \ H) z
    omega
  have hSub : insert w L ⊆ K.filter (Bare G z) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hxL
    · exact mem_filter.mpr ⟨hwK,hzw⟩
    · have hxJlow := (mem_inter.mp hxL).1
      have hxK := (mem_inter.mp hxL).2
      have hxFilt : x ∈ (J \ H).filter (Bare G z) := hFilter.symm ▸ hxJlow
      exact mem_filter.mpr ⟨hxK,(mem_filter.mp hxFilt).2⟩
  have hwL : w ∉ L := fun hwL => (mem_sdiff.mp (mem_inter.mp hwL).1).2 hwH
  have hCard := card_le_card hSub
  rw [card_insert_of_notMem hwL] at hCard
  change L.card + 1 ≤ bareContacts G K z at hCard
  have hh := hOthers z hzK hzv
  change L.card ≤ 1
  omega
#print axioms thirteen_ten_root_pinned_terminal_low_overlap_le_one_round4
end
end Erdos151.Order67.ElevenHighThirteen
