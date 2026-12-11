import Order67ThirteenHighTenSelectedMateTwoHighPrivateRound4
/-! Three of four low bare spokes meet a third old anchor ordinarily. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem thirteen_ten_four_low_spokes_meet_other_old_anchors_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    (hWidth : (K ∩ H).card = 5) {y t : Fin 67}
    (hy : y ∈ K ∩ H) (ht : t ∈ K ∩ H) (hyt : y ≠ t)
    (hy4 : spokes G H y = 4) :
    3 ≤ (((univ \ H).filter (Bare G y)).filter
      (fun x => ∃ a ∈ K, a ≠ y ∧ a ≠ t ∧ G.Adj x a)).card := by
  let B := (univ \ H).filter (Bare G y)
  let F := B.filter (fun x => ∃ a ∈ K, a ≠ y ∧ a ≠ t ∧ G.Adj x a)
  have hB4 : B.card = 4 := hy4
  have hPrivate (x : Fin 67) (hx : x ∈ B \ F) :
      ∀ a ∈ K, a ≠ y → a ≠ t → ¬ G.Adj x a := by
    intro a ha hay hat hxa
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,a,ha,hay,hat,hxa⟩)
  have hSmall : (B \ F).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx x' hx'
    by_contra hne
    have hxB := (mem_sdiff.mp hx).1
    have hx'B := (mem_sdiff.mp hx').1
    exact thirteen_ten_low_two_anchor_private_group_le_one_round4
      hG hNo14 hAlpha hLow hGrade hK hK10 hWidth hy ht hyt
      (mem_sdiff.mp (mem_filter.mp hxB).1).2 (mem_sdiff.mp (mem_filter.mp hx'B).1).2
      hne (mem_filter.mp hxB).2 (mem_filter.mp hx'B).2 (hPrivate x hx) (hPrivate x' hx')
  have hPart := card_sdiff_add_card_inter B F
  rw [inter_eq_right.mpr (filter_subset _ _)] at hPart
  change (B \ F).card + F.card = B.card at hPart
  change 3 ≤ F.card
  omega

#print axioms thirteen_ten_four_low_spokes_meet_other_old_anchors_round4
end
end Erdos151.Order67.ElevenHighThirteen
