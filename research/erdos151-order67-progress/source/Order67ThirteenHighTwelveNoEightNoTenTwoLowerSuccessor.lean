import Order67ThirteenHighTwelveNoEightNineSixSuccessorChain

/-! Two lower-grade high neighbours force a (9,6) probe to retain all its high anchors. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_no_ten_nine_six_two_lower_successor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {d : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ z ∈ H, spokes G H z ≤ 7) (hB : ∀ z ∈ H, bareDegree G z ≤ 9)
    (hdH : d ∈ H) (hd9 : bareDegree G d = 9) (hd6 : spokes G H d = 6)
    (hOld : 2 ≤ ((bareRow G d ∩ H).filter (fun z => bareDegree G z ≤ 8)).card) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 11 ∧
      (J ∩ H).card = 7 ∧ (bareRow G d ∩ H) ⊆ J ∧
      4 ≤ bareContacts G (J \ H) d ∧ 7 ≤ bareContacts G J d := by
  let X := bareRow G d ∩ H
  let D := X.filter (fun z => bareDegree G z ≤ 8)
  have hX3 : X.card = 3 := by
    have h := (bare_row_cut (G := G) (H := H) d).1
    change X.card + spokes G H d = bareDegree G d at h
    omega
  have hRowSum : (∑ z ∈ X, bareDegree G z) ≤ 28 := by
    have h := sum_le_sum (s := X) (fun z hz => hB z (mem_inter.mp hz).2)
    rw [sum_const, smul_eq_mul, hX3] at h
    omega
  have hD2 : 2 ≤ D.card := hOld
  have hBound {I : Finset (Fin 67)} {m : ℕ} (hChain : EnlargementChain (bareRow G d) I m) :
      (∑ v ∈ I, bareDegree G v) + (D ∩ I).card ≤ 5 * I.card + 4 * (I ∩ H).card ∧
      2 + (I ∩ H).card ≤ (D ∩ I).card + 3 + 2 * m := by
    let S := I ∩ H
    let E := D ∩ I
    have hES : E ⊆ S := fun v hv => mem_inter.mpr
      ⟨(mem_inter.mp hv).2, (mem_inter.mp (mem_filter.mp (mem_inter.mp hv).1).1).2⟩
    have hGrade (v : Fin 67) (hv : v ∈ S) : bareDegree G v + (if v ∈ E then 1 else 0) ≤ 9 := by
      by_cases he : v ∈ E
      · have hc := (mem_filter.mp (mem_inter.mp he).1).2
        simp only [if_pos he]
        omega
      · simpa [he] using hB v (mem_inter.mp hv).2
    have hAdd : (∑ v ∈ S, if v ∈ E then (1 : ℕ) else 0) = E.card := by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hES, sum_const, smul_eq_mul, mul_one]
    have hHigh := sum_le_sum hGrade
    rw [sum_add_distrib, sum_const, smul_eq_mul, hAdd] at hHigh
    have hLow := sum_le_sum (s := I \ H) (fun v hv => ctx.lowGrade v (mem_sdiff.mp hv).2)
    rw [sum_const, smul_eq_mul] at hLow
    have hPart := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
    change (∑ v ∈ I \ (I ∩ H), bareDegree G v) + (∑ v ∈ S, bareDegree G v) = _ at hPart
    rw [sdiff_inter_self_left] at hPart
    have hSize : (I \ H).card + S.card = I.card := card_sdiff_add_card_inter I H
    have hDL := card_sdiff_add_card_inter D I
    change (D \ I).card + E.card = D.card at hDL
    have hLost := card_le_card (show D \ I ⊆ X \ I from
      fun v hv => mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hv).1).1, (mem_sdiff.mp hv).2⟩)
    have hGrowth := enlargement_chain_high_count (H := H) hChain
    change S.card + (X \ I).card ≤ X.card + 2 * m at hGrowth
    change _ + E.card ≤ 5 * I.card + 4 * S.card ∧ 2 + S.card ≤ E.card + 3 + 2 * m
    omega
  have hFloorWithExcess {I : Finset (Fin 67)} (hI : G.IsIndepSet I)
      (hRet : 0 < bareContacts G (I \ H) d) :
      effective G I + (bareContacts G I d - 2) ≤ ∑ v ∈ I, bareDegree G v := by
    have hdI := TwelveHighUpper.omitted_of_positive_low_contacts hI hRet
    have h := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hdI⟩)
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
    omega
  rcases rank_twelve_no_eight_nine_six_successor_with_both_chains ctx hH hAlpha hSp hdH hd9 hd6 hRowSum
    with ⟨I, hI, hLocal, hI10, hWidth, hRet, hTotal, hChain⟩ |
      ⟨J, hJ, hLocal, hJ11, hWidth, hRet, hTotal, hChain⟩
  · have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten ctx.fourFree ctx.no14 hI hLocal hI10
    have hRaw := hFloorWithExcess hI (by omega)
    obtain ⟨hUpper, hKeep⟩ := hBound hChain
    omega
  · have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal hJ11
    have hRaw := hFloorWithExcess hJ (by omega)
    obtain ⟨hUpper, hKeep⟩ := hBound hChain
    have hWidth7 : (J ∩ H).card = 7 := by omega
    have hKeepAll := (enlargement_chain_of_full_high_gain (H := H) hChain
      (by change (J ∩ H).card = X.card + 2 * 2; omega)).1
    exact ⟨J, hJ, hLocal, hJ11, hWidth7, hKeepAll, hRet, hTotal⟩

#print axioms rank_twelve_no_eight_no_ten_nine_six_two_lower_successor
end Erdos151.Order67
