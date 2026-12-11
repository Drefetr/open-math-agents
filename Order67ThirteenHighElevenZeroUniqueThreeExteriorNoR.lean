import Order67ThirteenHighElevenZeroUniqueFourCenter
import Order67ThirteenHighElevenZeroUniqueThreeExteriorNoD

/-! If the three-spoke hub has a grade-ten spoke, its exterior has no ten-five high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_zero_unique_three_old_ten_no_exterior_R
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p s w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hs : s ∈ H.filter (Bare G p)) (hs10 : bareDegree G s = 10)
    (hw : w ∈ H \ insert p (H.filter (Bare G p))) (hw10 : bareDegree G w = 10) :
    spokes G H w ≠ 5 := by
  intro hw5
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let A := bareRow G w
  obtain ⟨_,hFull,hIndW⟩ := rank_eleven_zero_unique_three_old_ten_full_exterior
    c hH hAlpha hZero hpH hp11 hp3 hUnique hs hs10
  have hwH := (mem_sdiff.mp hw).1
  have hsH := (mem_filter.mp hs).1
  have hNotP : ¬ Bare G w p := by
    intro hb
    have hRev : Bare G p w := ⟨hb.1.symm,fun ⟨x,hxp,hxw⟩ => hb.2 ⟨x,hxw,hxp⟩⟩
    exact (mem_sdiff.mp hw).2 (mem_insert_of_mem (mem_filter.mpr ⟨hwH,hRev⟩))
  have hOld : A ∩ H ⊆ S := by
    intro x hx
    obtain ⟨hxA,hxH⟩ := mem_inter.mp hx
    have hwx := (mem_filter.mp hxA).2
    by_contra hxS
    have hxp : x ≠ p := fun h => hNotP (h ▸ hwx)
    have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxS⟩
    exact hIndW hw hxW hwx.1.ne hwx.1
  have hNoD (x : Fin 67) (hxH : x ∈ H) (hxp : x ≠ p) (hx10 : bareDegree G x = 10) :
      spokes G H x ≠ 6 := by
    by_cases hxS : x ∈ S
    · exact rank_eleven_zero_unique_three_no_D_spoke
        c hH hAlpha hZero hpH hp11 hp3 hUnique hxS hx10
    · have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxS⟩
      exact rank_eleven_zero_unique_hub_independent_exterior_no_D
        c hH hAlpha hZero hpH hp11 hUnique hIndW hxW hx10
  have hRawCap (B : Finset (Fin 67)) (hpB : p ∉ B) :
      2 * (∑ x ∈ B, bareDegree G x) ≤
        10 * B.card + 8 * (B ∩ H).card + sevenDeficit G H B := by
    have hEach : ∀ x ∈ B ∩ H, 2 * bareDegree G x ≤ 18 + (7 - spokes G H x) := by
      intro x hx
      obtain ⟨hxB,hxH⟩ := mem_inter.mp hx
      have hxp : x ≠ p := fun he => hpB (he ▸ hxB)
      have hb := hUnique x hxH hxp
      by_cases he : bareDegree G x = 10
      · have hSp := rank_eleven_pointwise_raw_deficit_cap c hH hAlpha hxH
        have hn := hNoD x hxH hxp he
        omega
      · omega
    have hHigh := sum_le_sum hEach
    rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at hHigh
    change _ ≤ _ + sevenDeficit G H B at hHigh
    have hLow := sum_le_sum (s := B \ H) (f := bareDegree G) (g := fun _ => 5)
      (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const,smul_eq_mul] at hLow
    have hSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : B ∩ H ⊆ B)
    rw [sdiff_inter_self_left] at hSplit
    have hCard := card_sdiff_add_card_inter B H
    omega
  have hA10 : A.card = 10 := (TwelveHighUpper.bare_row_card w).trans hw10
  have hA5 : (A ∩ H).card = 5 := by
    have h := (bare_row_cut (G := G) (H := H) w).1
    change (A ∩ H).card + spokes G H w = bareDegree G w at h
    omega
  have hAInd : G.IsIndepSet A := TwelveHighUpper.bare_row_independent w
  have hpA : p ∉ A := fun h => hNotP (mem_filter.mp h).2
  have hBHigh : bareRow G p ∩ H = S := by ext x; simp [S,bareRow,and_comm]
  have hHub := (rank_eleven_zero_grade_eleven_center_profile
    c hH hAlpha hZero hpH hp11 hBHigh).1
  unfold sevenDeficit at hHub
  rw [hBHigh] at hHub
  have hDeltaA : sevenDeficit G H A ≤ 4 := by
    have h := sum_le_sum_of_subset_of_nonneg (f := fun x => 7 - spokes G H x)
      hOld (fun _ _ _ => Nat.zero_le _)
    change sevenDeficit G H A ≤ _ at h
    omega
  have hwA : w ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hNonlocal : ¬ OrdinaryLocal G A := by
    intro hLocal
    have hEff := effective_floor_at_local_ten c.fourFree c.no14 hAInd hLocal hA10
    change 63 ≤ effective G A at hEff
    have hCenter : bareContacts G A w = 10 := by
      have hf : A.filter (Bare G w) = A := filter_eq_self.mpr fun x hx => (mem_filter.mp hx).2
      change (A.filter (Bare G w)).card = 10
      rw [hf,hA10]
    have hPSub : A ∩ H ⊆ A.filter (Bare G p) := fun x hx =>
      mem_filter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (hOld hx)).2⟩
    have hP := card_le_card hPSub
    change (A ∩ H).card ≤ bareContacts G A p at hP
    have hpw : p ≠ w := fun he => (mem_sdiff.mp hw).2 (he ▸ mem_insert_self p S)
    have hPair : ({p,w} : Finset (Fin 67)) ⊆ univ \ A :=
      insert_subset (mem_sdiff.mpr ⟨mem_univ _,hpA⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _,hwA⟩))
    have hEx := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G A x - 2)
      hPair (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simpa using hpw),sum_singleton] at hEx
    have hRaw := bareDegree_sum_eq_effective_add_excess hAInd
    change (∑ x ∈ A, bareDegree G x) = effective G A +
      ∑ x ∈ univ \ A, (bareContacts G A x - 2) at hRaw
    have hCap := hRawCap A hpA
    omega
  obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hAInd hNonlocal
  have hJ11 : J.card = 11 := hStep.size.trans (by rw [hA10])
  have hLost : (A \ J).card ≤ 1 := hStep.lost
  have hPart := card_sdiff_add_card_inter A J
  have hRetain : A ∩ J ⊆ J.filter (Bare G w) := fun x hx =>
    mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
  have hCC := card_le_card hRetain
  change (A ∩ J).card ≤ bareContacts G J w at hCC
  have hJC : 9 ≤ bareContacts G J w := by omega
  have hwJ : w ∉ J := by
    intro h
    have hpos : 0 < (J.filter (Bare G w)).card := by change 0 < bareContacts G J w; omega
    obtain ⟨x,hx⟩ := card_pos.mp hpos
    have hb := (mem_filter.mp hx).2
    exact hJ h (mem_filter.mp hx).1 hb.1.ne hb.1
  have hpJ : p ∉ J := by
    intro hp
    have hSubLost : A ∩ H ⊆ A \ J := by
      intro x hx
      refine mem_sdiff.mpr ⟨(mem_inter.mp hx).1,?_⟩
      intro hxJ
      have hpx := (mem_filter.mp (hOld hx)).2
      exact hJ hp hxJ hpx.1.ne hpx.1
    have hh := card_le_card hSubLost
    omega
  have hJLocal := ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)
  have hEff := effective_floor_at_local_eleven c.fourFree c.no14 hJ hJLocal hJ11
  change 74 ≤ effective G J at hEff
  have hAlo : (A \ H).card = 5 := by
    have h := card_sdiff_add_card_inter A H
    omega
  have hLoLost := card_le_card (sdiff_subset_sdiff_left J (sdiff_subset : A \ H ⊆ A))
  have hLoPart := card_sdiff_add_card_inter (A \ H) J
  have hLoSub : (A \ H) ∩ J ⊆ (J \ H).filter (Bare G w) := by
    intro x hx
    obtain ⟨hxA,hxH⟩ := mem_sdiff.mp (mem_inter.mp hx).1
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hx).2,hxH⟩,(mem_filter.mp hxA).2⟩
  have hLoCard := card_le_card hLoSub
  change _ ≤ bareContacts G (J \ H) w at hLoCard
  have hLow : 4 ≤ bareContacts G (J \ H) w := by omega
  have hEmpty : isolates G H = ∅ := card_eq_zero.mp hZero
  have hIso : ∀ x ∈ isolates G H, ∀ y ∈ H, ¬ G.Adj x y := by rw [hEmpty]; simp
  have hMark := rank_eleven_isolated_marked_budget c hH hIso hJ (mem_sdiff.mpr ⟨hwH,hwJ⟩)
  simp [hEmpty,hJ11] at hMark
  change effective G J + bareContacts G (J \ H) w + sevenDeficit G H J ≤ 81 at hMark
  have hDelta : sevenDeficit G H J ≤ 3 := by omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  have hwOut : w ∈ univ \ J := mem_sdiff.mpr ⟨mem_univ _,hwJ⟩
  have hwEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) hwOut
  have hCap := hRawCap J hpJ
  have hChain : EnlargementChain A J 1 := .step hStep.size hStep.lost (.refl J)
  have hWidth := enlargement_chain_high_count (H := H) hChain
  change (J ∩ H).card + ((A ∩ H) \ J).card ≤ (A ∩ H).card + 2 * 1 at hWidth
  have hSeven : (J ∩ H).card = 7 := by omega
  have hKeep : A ∩ H ⊆ J := by
    apply sdiff_eq_empty_iff_subset.mp
    apply card_eq_zero.mp
    omega
  have hws : Bare G w s := by
    have hsw := (mem_filter.mp (hFull hw)).2
    exact ⟨hsw.1.symm,fun ⟨x,hxw,hxs⟩ => hsw.2 ⟨x,hxs,hxw⟩⟩
  have hsJ := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hws⟩,hsH⟩)
  have hJsub : J ∩ H ⊆ J.filter (Bare G p) := by
    intro x hx
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
    have hxS : x ∈ S := by
      by_contra hn
      have hxp : x ≠ p := fun he => hpJ (he ▸ hxJ)
      have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,fun hm => (mem_insert.mp hm).elim hxp hn⟩
      have hsx := (mem_filter.mp (hFull hxW)).2
      exact hJ hsJ hxJ hsx.1.ne hsx.1
    exact mem_filter.mpr ⟨hxJ,(mem_filter.mp hxS).2⟩
  have hP := card_le_card hJsub
  change (J ∩ H).card ≤ bareContacts G J p at hP
  have hpw : p ≠ w := fun he => (mem_sdiff.mp hw).2 (he ▸ mem_insert_self p S)
  have hPair : ({p,w} : Finset (Fin 67)) ⊆ univ \ J :=
    insert_subset (mem_sdiff.mpr ⟨mem_univ _,hpJ⟩) (singleton_subset_iff.mpr hwOut)
  have hEx := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G J x - 2)
    hPair (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using hpw),sum_singleton] at hEx
  omega

#print axioms rank_eleven_zero_unique_three_old_ten_no_exterior_R
end Erdos151.Order67
