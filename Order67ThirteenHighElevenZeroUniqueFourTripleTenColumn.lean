import Order67ThirteenHighElevenZeroUniqueFourLowColumnTen

/-! A grade-ten vertex in a four-spoke hub's exterior triple must have a large column. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)

open Classical in
theorem rank_eleven_zero_unique_four_triple_ten_column
    {G : SimpleGraph (Fin 67)} {H U : Finset (Fin 67)} {p w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp4 : spokes G H p = 4)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hU : G.IsIndepSet U) (hU3 : U.card = 3)
    (hSub : U ⊆ H \ insert p (H.filter (Bare G p))) (hw : w ∈ U)
    (hw10 : bareDegree G w = 10) :
    bareContacts G (H.filter (Bare G p)) w = 3 := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  have hwW : w ∈ W := hSub hw
  have hwH := (mem_sdiff.mp hwW).1
  have hwp : w ≠ p := fun h => (mem_sdiff.mp hwW).2 (h ▸ mem_insert_self _ _)
  have hNotP : ¬ Bare G w p := by
    intro hb
    have hReverse : Bare G p w := ⟨hb.1.symm,fun ⟨x,hxp,hxw⟩ => hb.2 ⟨x,hxw,hxp⟩⟩
    exact (mem_sdiff.mp hwW).2 (mem_insert_of_mem (mem_filter.mpr ⟨hwH,hReverse⟩))
  obtain ⟨hCap,hLarge,_⟩ := rank_eleven_zero_unique_four_columns
    c hH hAlpha hZero hpH hp11 hp4 hUnique
  change bareContacts G S w = 3
  have hwCap : bareContacts G S w ≤ 3 := hCap w hwW
  by_contra hwNe
  have hwSmall : bareContacts G S w ≤ 2 := by omega
  have hw6 := rank_eleven_zero_unique_four_low_column_ten_spokes
    c hH hAlpha hpH hp11 hp4 hU hU3 hSub hw hw10 hwSmall
  obtain ⟨J,hJ,hwJ,hJ6,_,hD2,hTypes,_,hCross⟩ :=
    rank_eleven_zero_eights_ten_six_saturated_successor_off_unique_hub
      c hH hAlpha hZero p hUnique hNotP hwH hw10 hw6
  have hEmpty : isolates G H = ∅ := card_eq_zero.mp hZero
  rw [hEmpty,sdiff_empty] at hTypes
  have hpJ : p ∉ J := by
    intro h
    rcases hTypes p (mem_inter.mpr ⟨h,hpH⟩) with ht | ht <;> omega
  have hpSpace : p ∈ ((H \ isolates G H) \ J).erase w := by
    simp [hEmpty,hpH,hpJ,hwp.symm]
  have hAtP := hCross p hpSpace
  rw [hEmpty,sdiff_empty] at hAtP
  have hS2 : (J ∩ S).card = 2 := by
    change ((J ∩ H).filter (Bare G p)).card = 2 at hAtP
    rw [← hAtP]
    congr 1
    ext x
    simp [S,and_assoc]
  have hSplit : (J ∩ H) \ S = J ∩ W := by
    ext x
    simp only [W,mem_sdiff,mem_inter,mem_insert]
    have hx : x ∈ J → x ≠ p := fun h he => hpJ (he ▸ h)
    tauto
  have hW4 : (J ∩ W).card = 4 := by
    have h := card_sdiff_add_card_inter (J ∩ H) S
    rw [hSplit, inter_assoc, inter_eq_right.mpr (filter_subset _ _),hS2,hJ6] at h
    omega
  have hW5 : W.card = 5 := by
    have hpS : p ∉ S := fun hx => (mem_filter.mp hx).2.1.ne rfl
    have hS7 : S.card = 7 := by
      obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) p
      rw [hr] at h
      change S.card + spokes G H p = bareDegree G p at h
      omega
    have hSub' : insert p S ⊆ H := insert_subset hpH (filter_subset _ _)
    change (H \ insert p S).card = 5
    rw [card_sdiff_of_subset hSub',card_insert_of_notMem hpS,hS7,hH]
  have hAllW : J ∩ W = W.erase w := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨hxJ,hxW⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨fun he => hwJ (he ▸ hxJ),hxW⟩
    · rw [card_erase_of_mem hwW,hW5,hW4]
  have hDsub : (J ∩ H).filter (fun x => bareDegree G x = 10 ∧ spokes G H x = 6) ⊆
      W.filter (fun x => 3 ≤ bareContacts G S x) := by
    intro x hx
    obtain ⟨hxJH,hx10,hx6⟩ := mem_filter.mp hx
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp hxJH
    have hxS : x ∉ S := fun hxS =>
      rank_eleven_zero_unique_four_no_D_spoke c hH hAlpha hZero hpH hp11 hp4 hUnique hxS hx10 hx6
    have hxp : x ≠ p := fun he => hpJ (he ▸ hxJ)
    have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,by simp [hxp,hxS]⟩
    have hxNbr : H.filter (Bare G x) ⊆ insert w (S.filter (Bare G x)) := by
      intro y hy
      obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
      by_cases hyS : y ∈ S
      · exact mem_insert_of_mem (mem_filter.mpr ⟨hyS,hxy⟩)
      by_cases hyp : y = p
      · have hxpBare : Bare G x p := hyp ▸ hxy
        have hpx : Bare G p x :=
          ⟨hxpBare.1.symm,fun ⟨z,hzp,hzx⟩ => hxpBare.2 ⟨z,hzx,hzp⟩⟩
        exact (hxS (mem_filter.mpr ⟨hxH,hpx⟩)).elim
      by_cases hyw : y = w
      · exact mem_insert.mpr (Or.inl hyw)
      have hyW : y ∈ W := mem_sdiff.mpr ⟨hyH,by simp [hyp,hyS]⟩
      have hyJ : y ∈ J := by
        have hy : y ∈ W.erase w := mem_erase.mpr ⟨hyw,hyW⟩
        rw [←hAllW] at hy
        exact (mem_inter.mp hy).1
      exact (hJ hxJ hyJ hxy.1.ne hxy.1).elim
    have hNbr := (card_le_card hxNbr).trans (card_insert_le _ _)
    change bareContacts G H x ≤ bareContacts G S x + 1 at hNbr
    obtain ⟨hcut,hrow⟩ := bare_row_cut (G := G) (H := H) x
    rw [hrow] at hcut
    exact mem_filter.mpr ⟨hxW,by omega⟩
  have hDle := (card_le_card hDsub).trans hLarge
  omega

#print axioms rank_eleven_zero_unique_four_triple_ten_column
end Erdos151.Order67
