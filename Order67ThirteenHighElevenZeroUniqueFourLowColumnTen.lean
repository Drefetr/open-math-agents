import Order67ThirteenHighElevenZeroUniqueFourNoDSpoke

/-! A degree-ten vertex in a hub's independent exterior triple with a small column has six spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)

open Classical in
theorem rank_eleven_zero_unique_four_low_column_ten_spokes
    {G : SimpleGraph (Fin 67)} {H U : Finset (Fin 67)} {p w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp4 : spokes G H p = 4)
    (hU : G.IsIndepSet U) (hU3 : U.card = 3)
    (hSub : U ⊆ H \ insert p (H.filter (Bare G p))) (hw : w ∈ U)
    (hw10 : bareDegree G w = 10) (hCol : bareContacts G (H.filter (Bare G p)) w ≤ 2) :
    spokes G H w = 6 := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  change bareContacts G S w ≤ 2 at hCol
  have hwW := hSub hw
  have hwH := (mem_sdiff.mp hwW).1
  have hNotP : ¬ Bare G w p := by
    intro hwp
    have hpw : Bare G p w := ⟨hwp.1.symm,fun ⟨x,hxp,hxw⟩ => hwp.2 ⟨x,hxw,hxp⟩⟩
    exact (mem_sdiff.mp hwW).2 (mem_insert_of_mem (mem_filter.mpr ⟨hwH,hpw⟩))
  have hpS : p ∉ S := fun hx => (mem_filter.mp hx).2.1.ne rfl
  have hS7 : S.card = 7 := by
    obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) p
    rw [hr] at h
    change S.card + spokes G H p = bareDegree G p at h
    omega
  have hW5 : W.card = 5 := by
    have h : insert p S ⊆ H := insert_subset hpH (filter_subset _ _)
    change (H \ insert p S).card = 5
    rw [card_sdiff_of_subset h,card_insert_of_notMem hpS,hS7,hH]
  have hW2 : (W \ U).card = 2 := by rw [card_sdiff_of_subset hSub,hW5,hU3]
  have hFilterSub : H.filter (Bare G w) ⊆
      S.filter (Bare G w) ∪ (W \ U) := by
    intro x hx
    obtain ⟨hxH,hwx⟩ := mem_filter.mp hx
    by_cases hxS : x ∈ S
    · exact mem_union_left _ (mem_filter.mpr ⟨hxS,hwx⟩)
    · have hxp : x ≠ p := fun heq => hNotP (heq ▸ hwx)
      have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,by simp [hxp,hxS]⟩
      have hxU : x ∉ U := fun h => hU hw h hwx.1.ne hwx.1
      exact mem_union_right _ (mem_sdiff.mpr ⟨hxW,hxU⟩)
  have hBound := (card_le_card hFilterSub).trans (card_union_le _ _)
  change bareContacts G H w ≤ bareContacts G S w + (W \ U).card at hBound
  have hGrade := rank_eleven_pointwise_raw_deficit_cap c hH hAlpha hwH
  obtain ⟨hCut,hRow⟩ := bare_row_cut (G := G) (H := H) w
  rw [hRow] at hCut
  omega

#print axioms rank_eleven_zero_unique_four_low_column_ten_spokes
end Erdos151.Order67
