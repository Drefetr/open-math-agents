import Order67ThirteenHighTwelveNoPEightMixedProfiles

/-! A bare mixed root keeps one selected endpoint in each eight-spoke pair. -/
namespace Erdos151.Order67.EightMixedProbe

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare sum_outside_contacts)

open Classical in
theorem pair_mate_selected_of_omitted
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p x y : Fin 67}
    (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8) (hup : Bare G u p)
    (hx : x ∈ noPEightPairMembers G H) (hy : y ∈ noPEightPairMembers G H)
    (hxy : Bare G x y) (hxJ : x ∉ K.anchors) : y ∈ K.anchors := by
  let U := H.filter fun t => spokes G H t = 8
  let J := K.anchors
  have hxU : x ∈ U := (mem_filter.mp hx).1
  have hyU : y ∈ U := (mem_filter.mp hy).1
  obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
  obtain ⟨hyH,hy8⟩ := mem_filter.mp hyU
  have hRoot (a b : Fin 67) (ha8 : spokes G H a = 8) (ha : a ∈ H) (h : Bare G b a) : b ≠ u := by
    intro he
    have haEq := rank_twelve_no_eight_ten_eight_spoke_bare_mate_unique ctx hH hAlpha hP huH hu8 hpH ha hup
      (he ▸ h.1)
    exact hp8 (haEq.symm ▸ ha8)
  have hxu := hRoot y x hy8 hyH hxy
  have hyu := hRoot x y hx8 hxH (flipBare hxy)
  by_contra hyJ
  have hBudget := K.budget
  dsimp only at hBudget
  have hCutCap := K.count_upper
  have hCases : (J ∩ U).card = 5 ∨ (J ∩ U).card = 6 := by
    change 10 + _ + _ + _ ≤ 2 * (J ∩ U).card at hBudget
    change (J ∩ U).card ≤ 6 at hCutCap
    omega
  rcases hCases with h5 | h6
  · have hRow := no_p_eight_spoke_high_row_of_bare_mate ctx hH hAlpha hP hxH hx8 hyH hxy
    have hxO : x ∈ (H \ J).erase u := mem_erase.mpr ⟨hxu,mem_sdiff.mpr ⟨hxH,hxJ⟩⟩
    have hCol := (K.five_spokes_and_columns h5).2 x hxO
    change (if x ∈ U then 1 else 2) ≤ bareContacts G (J ∩ H) x at hCol
    rw [if_pos hxU] at hCol
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < ((J ∩ H).filter (Bare G x)).card from hCol)
    obtain ⟨htS,hxt⟩ := mem_filter.mp ht
    have hIn : t ∈ H.filter (Bare G x) := mem_filter.mpr ⟨(mem_inter.mp htS).2,hxt⟩
    exact hyJ (mem_singleton.mp (hRow ▸ hIn) ▸ (mem_inter.mp htS).1)
  · have hO : (U \ J).card = 2 := by
      have hh := card_sdiff_add_card_inter U J
      rw [inter_comm,h6,show U.card = 8 from h8] at hh
      omega
    have huO : u ∈ U \ J := mem_sdiff.mpr ⟨mem_filter.mpr ⟨huH,hu8⟩,K.root_omitted⟩
    have hxO : x ∈ U \ J := mem_sdiff.mpr ⟨hxU,hxJ⟩
    have hyO : y ∈ U \ J := mem_sdiff.mpr ⟨hyU,hyJ⟩
    have hXY : ({x,y} : Finset (Fin 67)).card = 2 := by
      rw [card_insert_of_notMem (fun h => hxy.1.ne (mem_singleton.mp h)),card_singleton]
    have hEq : ({x,y} : Finset (Fin 67)) = U \ J := eq_of_subset_of_card_le
      (insert_subset hxO (singleton_subset_iff.mpr hyO)) (by rw [hXY,hO])
    have h := hEq.symm ▸ huO
    rw [mem_insert,mem_singleton] at h
    exact h.elim (fun h => hxu h.symm) (fun h => hyu h.symm)

#print axioms pair_mate_selected_of_omitted

open Classical in
theorem pair_member_count
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}
    (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8) (hup : Bare G u p) :
    (noPEightPairMembers G H).card = 2 * (K.anchors ∩ noPEightPairMembers G H).card := by
  let M := noPEightPairMembers G H
  let S := K.anchors ∩ M
  have hMH : M ⊆ H := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have hR (x : Fin 67) (hx : x ∈ M) : ∃ y ∈ M, H.filter (Bare G x) = {y} ∧ Bare G x y := by
    obtain ⟨y,hy,hxy⟩ := no_p_eight_pair_has_mate hx
    exact ⟨y,hy,no_p_eight_spoke_high_row_of_bare_mate ctx hH hAlpha hP (hMH hx)
      (mem_filter.mp (mem_filter.mp hx).1).2 (hMH hy) hxy,hxy⟩
  have hOne {A : Finset (Fin 67)} {x y : Fin 67} (hAH : A ⊆ H) (hRow : H.filter (Bare G x) = {y})
      (hy : y ∈ A) (hxy : Bare G x y) : bareContacts G A x = 1 := by
    have hSub := filter_subset_filter (Bare G x) hAH
    rw [hRow] at hSub
    have h := Subset.antisymm hSub (singleton_subset_iff.mpr (mem_filter.mpr ⟨hy,hxy⟩))
    change (A.filter (Bare G x)).card = 1
    rw [h,card_singleton]
  have hFrom (x : Fin 67) (hx : x ∈ M \ S) : bareContacts G S x = 1 := by
    obtain ⟨hxM,hxS⟩ := mem_sdiff.mp hx
    obtain ⟨y,hy,hxyRow,hxy⟩ := hR x hxM
    have hxJ : x ∉ K.anchors := fun h => hxS (mem_inter.mpr ⟨h,hxM⟩)
    have hyJ := K.pair_mate_selected_of_omitted ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup hxM hy hxy hxJ
    exact hOne (inter_subset_right.trans hMH) hxyRow (mem_inter.mpr ⟨hyJ,hy⟩) hxy
  have hTo (x : Fin 67) (hx : x ∈ S) : bareContacts G M x = 1 := by
    obtain ⟨y,hy,hxyRow,hxy⟩ := hR x (mem_inter.mp hx).2
    exact hOne hMH hxyRow hy hxy
  have hCount := sum_outside_contacts (H := M) (K.indep.mono (coe_subset.mpr (show S ⊆ K.anchors from inter_subset_left)))
  rw [sum_congr rfl hFrom,sum_congr rfl hTo,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hCount
  have hSplit := card_sdiff_add_card_inter M S
  rw [inter_eq_right.mpr (show S ⊆ M from inter_subset_right)] at hSplit
  change M.card = 2 * S.card
  omega

#print axioms pair_member_count
end Erdos151.Order67.EightMixedProbe
