import Order67ThirteenHighElevenBareDegreeTenRound4
import Order67ThirteenHighElevenOneUnconditional
import Order67ThirteenHighElevenZeroTenSixComplete
import Order67ThirteenHighElevenIsolatedRawDeficit

/-! Crossing the grade-ten row against the marked budget at independence eleven. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (effective spokes)
open ManyHigh (bareRow bare_row_cut)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u v : Fin 67}

theorem rank_eleven_nine_retained_four_low_width_at_least_seven (c : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 11) (hJ : G.IsIndepSet J) (hJ11 : J.card = 11)
    (hu : u ∈ H \ J) (hKeep : 9 ≤ bareContacts G J u) (hLow : 4 ≤ bareContacts G (J \ H) u) :
    7 ≤ (J ∩ H).card := by
  have hZero := rank_eleven_eight_spoke_highs_empty c hH hAlpha
  have hIso : ∀ x ∈ isolates G H, ∀ y ∈ H, ¬ G.Adj x y := by simp [hZero]
  have hTen (x : Fin 67) (hx : x ∈ H) := rank_eleven_high_bare_degree_le_ten_round4 c hH hAlpha hx
  have hSp (x : Fin 67) (hx : x ∈ H) (hb : bareDegree G x = 10) : spokes G H x ≤ 5 := by
    have hc := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha hx hb
    by_contra! hToo
    exact rank_eleven_zero_eights_no_ten_six_of_grade_cap c hH hAlpha (by simp [hZero]) hTen hx hb
      (Nat.le_antisymm hc hToo)
  have hf := effective_floor_at_local_eleven c.fourFree c.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)) hJ11
  have hMark := rank_eleven_isolated_marked_budget c hH hIso hJ hu
  simp only [hZero,card_empty,inter_empty,notMem_empty,if_false,Nat.mul_zero,Nat.add_zero] at hMark
  obtain ⟨hBound,hDef,_⟩ := rank_eleven_isolated_raw_ten_discount (J := J) c hIso hTen hSp
  simp only [hZero,inter_empty,card_empty,Nat.add_zero] at hBound
  have hEx := single_le_sum (s := univ \ J) (f := fun y => bareContacts G J y - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hu).2⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ y ∈ J, bareDegree G y) = effective G J + ∑ y ∈ univ \ J, (bareContacts G J y - 2) at hRaw
  change 74 ≤ effective G J at hf
  omega

theorem rank_eleven_grade_ten_four_low_or_five_pure (c : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (huH : u ∈ H) (hu10 : bareDegree G u = 10) (hu4 : 4 ≤ spokes G H u)
    (hv : v ∉ H ∨ 5 ≤ spokes G H u) (huv : G.Adj u v) : Bare G u v := by
  by_contra hNot
  let A := bareRow G u
  let J := insert v A
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
  have hvA : v ∉ A := fun h => hNot (mem_filter.mp h).2
  have hJ : G.IsIndepSet J := indep_insert_of_misses hA (fun y hy hvy =>
    (mem_filter.mp hy).2.2 ⟨v,huv.symm,hvy⟩)
  have hA10 : A.card = 10 := (TwelveHighUpper.bare_row_card u).trans hu10
  have hJ11 : J.card = 11 := by rw [show J = insert v A from rfl,card_insert_of_notMem hvA,hA10]
  have hSplit := (bare_row_cut (G := G) (H := H) u).1
  change (A ∩ H).card + spokes G H u = bareDegree G u at hSplit
  have hU : u ∉ J := by
    intro h
    rcases mem_insert.mp h with he | huA
    · exact huv.ne he
    · exact (mem_filter.mp huA).2.1.ne rfl
  have hKeep : A ⊆ J.filter (Bare G u) := fun y hy => mem_filter.mpr ⟨mem_insert_of_mem hy,(mem_filter.mp hy).2⟩
  have hKeepLow : A \ H ⊆ (J \ H).filter (Bare G u) := fun y hy =>
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hy).1,(mem_sdiff.mp hy).2⟩,
      (mem_filter.mp (mem_sdiff.mp hy).1).2⟩
  have ht : 9 ≤ bareContacts G J u := (by omega : 9 ≤ A.card).trans (card_le_card hKeep)
  have hPart := card_sdiff_add_card_inter A H
  have hl : 4 ≤ bareContacts G (J \ H) u := (by omega : 4 ≤ (A \ H).card).trans (card_le_card hKeepLow)
  have hWidth := rank_eleven_nine_retained_four_low_width_at_least_seven c hH hAlpha hJ hJ11
    (mem_sdiff.mpr ⟨huH,hU⟩) ht hl
  rcases hv with hv | hv
  · have hEq : J ∩ H = A ∩ H := by
      ext y
      simp only [J,mem_inter,mem_insert]
      exact ⟨fun ⟨hy,hyH⟩ => ⟨hy.resolve_left (fun he => hv (he ▸ hyH)),hyH⟩,fun ⟨hy,hyH⟩ => ⟨Or.inr hy,hyH⟩⟩
    rw [hEq] at hWidth
    omega
  · have hWidthUpper : (J ∩ H).card ≤ (A ∩ H).card + 1 := by
      apply le_trans _ (card_insert_le v (A ∩ H))
      apply card_le_card
      intro y hy
      obtain ⟨hyJ,hyH⟩ := mem_inter.mp hy
      rcases mem_insert.mp hyJ with rfl | hyA
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hyA,hyH⟩)
    omega

#print axioms rank_eleven_nine_retained_four_low_width_at_least_seven
#print axioms rank_eleven_grade_ten_four_low_or_five_pure
end Erdos151.Order67
