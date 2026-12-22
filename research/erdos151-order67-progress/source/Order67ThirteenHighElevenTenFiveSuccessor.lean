import Order67ThirteenHighElevenTenFivePurity

/-! A nonlocal (10,5) row forces at least two selected (9,7) highs in its successor. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (effective spokes retained_center_contact)
open ManyHigh (bareRow bare_row_cut)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}

theorem rank_eleven_maximum_a_contact_bound (c : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 11) (hJ : G.IsIndepSet J) (hJ11 : J.card = 11)
    (hu : u ∈ H \ J) :
    10 + bareContacts G J u + bareContacts G (J \ H) u ≤
      3 * (J ∩ H).card + ((J ∩ H).filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 7)).card := by
  have hZero := rank_eleven_eight_spoke_highs_empty c hH hAlpha
  have hIso : ∀ x ∈ isolates G H, ∀ y ∈ H, ¬ G.Adj x y := by simp [hZero]
  have hTen (x : Fin 67) (hx : x ∈ H) := rank_eleven_high_bare_degree_le_ten_round4 c hH hAlpha hx
  have hEach (x : Fin 67) (hx : x ∈ J ∩ H) :
      bareDegree G x ≤ 8 + (7 - spokes G H x) + (if bareDegree G x = 9 ∧ spokes G H x = 7 then 1 else 0) := by
    have hxH := (mem_inter.mp hx).2
    have hc8 := c.spokesCap x hxH
    have hcne : spokes G H x ≠ 8 := by
      intro h8
      have hxIso : x ∈ isolates G H := mem_filter.mpr ⟨hxH,h8⟩
      simpa [hZero] using hxIso
    have hb := hTen x hxH
    by_cases hBig : bareDegree G x = 10
    · have hs := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha hxH hBig
      have hs5 : spokes G H x ≤ 5 := by
        by_contra! hToo
        exact rank_eleven_zero_eights_no_ten_six_of_grade_cap c hH hAlpha (by simp [hZero]) hTen hxH hBig
          (Nat.le_antisymm hs hToo)
      simp [hBig] <;> omega
    · split <;> omega
  let A := (J ∩ H).filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 7)
  have hHi := sum_le_sum hEach
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] at hHi
  change (∑ x ∈ J ∩ H, bareDegree G x) ≤ (J ∩ H).card * 8 + sevenDeficit G H J + A.card at hHi
  have hUpper := c.raw_partition_bound J
  have hPart := card_sdiff_add_card_inter J H
  have hf : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)) hJ11
  have hMark := rank_eleven_isolated_marked_budget c hH hIso hJ hu
  simp only [hZero,card_empty,inter_empty,notMem_empty,if_false,Nat.mul_zero,Nat.add_zero] at hMark
  have hEx := single_le_sum (s := univ \ J) (f := fun y => bareContacts G J y - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hu).2⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ y ∈ J, bareDegree G y) = effective G J + ∑ y ∈ univ \ J, (bareContacts G J y - 2) at hRaw
  change 10 + bareContacts G J u + bareContacts G (J \ H) u ≤ 3 * (J ∩ H).card + A.card
  omega

theorem rank_eleven_nine_retained_four_low_requires_two_a (c : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 11) (hJ : G.IsIndepSet J) (hJ11 : J.card = 11)
    (hu : u ∈ H \ J) (hKeep : 9 ≤ bareContacts G J u) (hLow : 4 ≤ bareContacts G (J \ H) u)
    (hWidth : (J ∩ H).card ≤ 7) :
    2 ≤ ((J ∩ H).filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 7)).card := by
  have h := rank_eleven_maximum_a_contact_bound c hH hAlpha hJ hJ11 hu
  omega

theorem rank_eleven_nonlocal_ten_five_has_two_selected_a (c : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 11) (hu : u ∈ H) (hb : bareDegree G u = 10)
    (hc : spokes G H u = 5) (hNotLocal : ¬ OrdinaryLocal G (bareRow G u)) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryEnlargementStep G (bareRow G u) J ∧
      J.card = 11 ∧ (J ∩ H).card = 7 ∧ 2 ≤ ((J ∩ H).filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 7)).card := by
  let A := bareRow G u
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
  have hA10 : A.card = 10 := (TwelveHighUpper.bare_row_card u).trans hb
  obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hA hNotLocal
  have hJ11 : J.card = 11 := by rw [hStep.size,hA10]
  have hChain : EnlargementChain A J 1 := .step hStep.size hStep.lost (.refl J)
  obtain ⟨huJ,hKeep⟩ := retained_center_contact (fun y (hy : y ∈ A) => (mem_filter.mp hy).2) hJ hChain (by omega)
  have hs := (bare_row_cut (G := G) (H := H) u).1
  change (A ∩ H).card + spokes G H u = bareDegree G u at hs
  have hWidth := AtMostFiveHigh.step_high_bound (H := H) hStep
  have hL5 : (A \ H).card = 5 := by have := card_sdiff_add_card_inter A H; omega
  have hCut := card_sdiff_add_card_inter (A \ H) J
  have hLoss := (card_le_card (sdiff_subset_sdiff_left J (show A \ H ⊆ A from sdiff_subset))).trans hStep.lost
  have hRet : ((A \ H) ∩ J).card ≤ bareContacts G (J \ H) u := by
    apply card_le_card
    intro y hy
    obtain ⟨hyL,hyJ⟩ := mem_inter.mp hy
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyJ,(mem_sdiff.mp hyL).2⟩,(mem_filter.mp (mem_sdiff.mp hyL).1).2⟩
  have huO := mem_sdiff.mpr (show u ∈ H ∧ u ∉ J from ⟨hu,huJ⟩)
  have h7 := rank_eleven_nine_retained_four_low_width_at_least_seven c hH hAlpha hJ hJ11 huO (by omega) (by omega)
  exact ⟨J,hJ,hStep,hJ11,by omega,rank_eleven_nine_retained_four_low_requires_two_a c hH hAlpha hJ hJ11
    huO (by omega) (by omega) (by omega)⟩

#print axioms rank_eleven_maximum_a_contact_bound
#print axioms rank_eleven_nine_retained_four_low_requires_two_a
#print axioms rank_eleven_nonlocal_ten_five_has_two_selected_a

theorem rank_eleven_ten_five_has_ten_mate_or_two_a (c : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 11) (hu : u ∈ H) (hb : bareDegree G u = 10)
    (hc : spokes G H u = 5) :
    (∃ y ∈ H, Bare G u y ∧ bareDegree G y = 10) ∨
      2 ≤ (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 7)).card := by
  let A := bareRow G u
  by_cases hLoc : OrdinaryLocal G A
  · left
    by_contra! hNoMate
    have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
    have hA10 : A.card = 10 := (TwelveHighUpper.bare_row_card u).trans hb
    have hTop (y : Fin 67) (hy : y ∈ A ∩ H) : bareDegree G y ≤ 9 := by
      have hyH := (mem_inter.mp hy).2
      have hMax := rank_eleven_high_bare_degree_le_ten_round4 c hH hAlpha hyH
      have hn := hNoMate y hyH (mem_filter.mp (mem_inter.mp hy).1).2
      omega
    have hHi := sum_le_sum (s := A ∩ H) (g := fun _ => 9) hTop
    rw [sum_const,smul_eq_mul] at hHi
    have hs := (bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + spokes G H u = bareDegree G u at hs
    have hPart := card_sdiff_add_card_inter A H
    have hCap := c.raw_partition_bound A
    have hU : u ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
    have hKeep : bareContacts G A u = 10 := by
      change (A.filter (Bare G u)).card = 10
      have he : A.filter (Bare G u) = A := filter_eq_self.mpr (fun y hy => (mem_filter.mp hy).2)
      rw [he,hA10]
    have hEx := single_le_sum (s := univ \ A) (f := fun y => bareContacts G A y - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hU⟩)
    have hf : 63 ≤ effective G A := effective_floor_at_local_ten c.fourFree c.no14 hA hLoc hA10
    have hRaw := bareDegree_sum_eq_effective_add_excess hA
    change (∑ y ∈ A, bareDegree G y) = effective G A + ∑ y ∈ univ \ A, (bareContacts G A y - 2) at hRaw
    omega
  · right
    obtain ⟨J,_,_,_,_,hTwo⟩ := rank_eleven_nonlocal_ten_five_has_two_selected_a c hH hAlpha hu hb hc hLoc
    exact hTwo.trans (card_le_card (filter_subset_filter _ inter_subset_right))

#print axioms rank_eleven_ten_five_has_ten_mate_or_two_a
end Erdos151.Order67
